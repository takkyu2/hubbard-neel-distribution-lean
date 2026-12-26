module

public import Hubbard.LogBound

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Electron.Charge

open Real
variable {a b u v x y z : ℝ} {m q : ℕ}

open XY ChargeFlow Exchange Support
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)} {ρ β c R t : ℝ} {n : ℕ}



def schedule (q : ℕ) (y ρ : ℝ) : Timing where
  depth := q
  degree := q
  wait := 8*(ρ+(q:ℝ))
  price := exp (3*y)
  drift := exp (2*ρ-8*y)
  flash := exp (-3*y)
  scale := exp (40*y)

/-- A sufficient regime for the local observation bound.  The large
numerical margins are used only to control polynomial factors. -/
structure Range (Y : Finset (Site L)) (q : ℕ) (y ρ β c : ℝ) : Prop where
  large : 4096 ≤ y
  fast : 1000*y ≤ ρ
  deep : 1000*y ≤ q
  depth : (q:ℝ) ≤ exp y
  volume : ((Halo.grow Y (5*q)).card:ℝ) ≤ exp y
  floor : exp (-(q:ℝ)/4) ≤ β
  input : 0 ≤ c
  spare : exp y * c ≤ β



namespace Range
local notation "p₀" => schedule q y ρ
local notation "r₀" => exp (-ρ)
variable (h : Range Y q y ρ β c)
include h



theorem margin : 4096 ≤ exp y :=
  h.large.trans (by linarith only [add_one_le_exp y])

theorem two : 2 ≤ exp y := by linarith only [h.margin]
theorem yp : 0 < y := by linarith only [h.large]
theorem rp : 0 < ρ := by linarith only [h.fast,h.yp]
theorem bpos : 0 < β := lt_of_lt_of_le (exp_pos _) h.floor

theorem q2 : 2 ≤ q := by
  have ht : (2:ℝ) ≤ q := by linarith only [h.deep,h.large]
  exact_mod_cast ht

theorem const (hx : |x| ≤ 4096) : LogLe x y := hx.trans h.margin

theorem depth_bound : LogLe (q:ℝ) y := .of_nonneg (by positivity) h.depth

theorem card (hs : Ω ⊆ Halo.grow Y (5*q)) : LogLe (Ω.card:ℝ) y :=
  .of_nonneg (by positivity) (le_trans (by exact_mod_cast Finset.card_le_card hs) h.volume)

theorem touch_count (he : Even (L+3)) (hs : Ω ⊆ Halo.grow Y (5*q)) :
    LogLe ((touch he Ω).card:ℝ) (2*y) := by
  refine .of_nonneg (by positivity) ?_
  have hh := (h.card hs).times (h.const (by norm_num : |(4:ℝ)| ≤ 4096))
  exact le_trans (by exact_mod_cast touch_le he Ω) (hh.mono (by linarith : y+y ≤ 2*y)).out

theorem price_raw : LogLe (price 24 q) (2*y) := by
  have hh : price 24 q ≤ 864 * exp y := by
    rw [price,abs_of_pos (by norm_num)]
    linarith only [h.depth,h.margin]
  exact .of_nonneg (price_nonneg ..) (hh.trans (by rw [two_mul,exp_add];gcongr;linarith only [h.margin]))

omit h in
theorem jump_eq : (p₀).jump = exp (80*y) := by
  change (exp (40*y))^2 = _
  rw [sq,← exp_add];congr 1;ring



omit h in
theorem jump_pos : 0 < (p₀).jump := by rw [jump_eq];exact exp_pos _

theorem count_bound : LogLe (Grid.count q) (2*y) := by
  apply LogLe.of_nonneg (Grid.count_pos q).le
  rw [Grid.count,two_mul y,exp_add]
  nlinarith only [h.depth,h.margin]

theorem price_next : price 24 (q+1) ≤ (p₀).price := by
  have hg : price 24 (q+1) ≤ 1440 * exp y := by
    rw [price,abs_of_pos (by norm_num),Nat.cast_succ]
    linarith only [h.depth,h.margin]
  exact hg.trans (((h.const (by norm_num : |(1440:ℝ)| ≤ 4096)).times
    (.exact_exp y)).mono (by linarith only [h.yp] : y+y ≤ 3*y)).out

theorem duration_bound (hs : Ω ⊆ Halo.grow Y (5*q)) :
    LogLe (Mask.duration Ω) (3*y) := by
  have h₀ := (h.card hs).plus (h.const (by norm_num : |(1:ℝ)|≤4096)) h.two
    (le_refl (y+y)) le_rfl
  have h₁ : |1+π^2| ≤ 4096 := by
    rw [abs_of_pos (by positivity)]
    nlinarith only [pow_le_pow_left₀ pi_pos.le pi_le_four 2]
  exact (h₀.times (h.const h₁)).mono (by linarith)

theorem sample_fee : LogLe (Grid.fee q) (5*y) := by
  exact (((h.const (by norm_num : |(2:ℝ)|≤4096)).times h.count_bound).times
    (h.depth_bound.power 2)).mono (by norm_num;linarith)


end Range
end Hubbard.Electron.Charge

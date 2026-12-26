module

public import Hubbard.DeepRange

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Electron.Charge

open Real
variable {a b u v x y z : ℝ} {m q : ℕ}

open XY ChargeFlow Exchange Support
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)} {ρ β c R t : ℝ} {n : ℕ}



namespace Range
local notation "p₀" => schedule q y ρ
local notation "r₀" => exp (-ρ)
variable (h : Range Y q y ρ β c)
include h



theorem minimum_wait : 1 ≤ (p₀).wait := by
  change 1 ≤ 8*(ρ+(q:ℝ))
  linarith only [h.fast,h.large,Nat.cast_nonneg (α:=ℝ) q]

theorem wait_bound : LogLe (p₀).wait (ρ/2) := by
  have hρ : LogLe ρ (ρ/4) := by
    have ht := add_one_le_exp (ρ/8)
    have hv : 8 ≤ exp (ρ/8) := by linarith only [h.large,h.fast,ht]
    refine .of_nonneg h.rp.le ?_
    rw [show ρ/4 = ρ/8 + ρ/8 by ring,exp_add]
    nlinarith only [ht,hv]
  have hu : LogLe (ρ+q) (ρ/4+y) := hρ.plus h.depth_bound h.two le_rfl
    (by linarith only [h.fast,h.yp])
  exact ((h.const (by norm_num : |(8:ℝ)|≤4096)).times hu).mono
    (by linarith only [h.fast,h.yp])

theorem before_bound : LogLe ((p₀).before (3*q)) (ρ/2+2*y) := by
  have hh : LogLe ((↑(3*q:ℕ):ℝ)+1) (2*y) := by
    apply LogLe.of_nonneg (by positivity)
    push_cast
    rw [two_mul y,exp_add]
    nlinarith only [h.depth,h.margin]
  exact (hh.times h.wait_bound).mono (by linarith)

theorem long (hs : Ω ⊆ Halo.grow Y (5*q)) :
    Mask.duration Ω ≤ (p₀).drift :=
  ((h.duration_bound hs).mono (by linarith only [h.fast,h.yp] : 3*y ≤ 2*ρ-8*y)).out

theorem time_bound (hs : Ω ⊆ Halo.grow Y (5*q))
    (ht : t ∈ Set.Icc 0 (max ((p₀).before (3*q)) (Mask.duration Ω))) :
    LogLe t (ρ/2+2*y) :=
  .of_nonneg ht.1 (ht.2.trans (max_le h.before_bound.out
    ((h.duration_bound hs).mono (by linarith only [h.fast,h.yp])).out))



theorem small (hx : LogLe x a) (ha : a ≤ -y) (hb : 0 < b) (hu : b ≤ 4096) :
    x ≤ 1/b := by
  refine (hx.mono ha).out.trans ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le hb (hu.trans h.margin)

omit h in
theorem hop : LogLe |r₀| (-ρ) := by
  rw [abs_of_pos (exp_pos _)]
  exact .exact_exp _

theorem tail : |r₀| * price 24 q ≤ 1/8 := by
  exact h.small ((hop (ρ:=ρ)).times h.price_raw) (by linarith only [h.fast,h.yp])
    (by norm_num) (by norm_num)

theorem jump_price : LogLe (price (24*(p₀).jump) q) (82*y) := by
  rw [jump_eq,show price (24*exp (80*y)) q = price 24 q * exp (80*y) by
    rw [price,price,abs_mul,abs_of_pos (exp_pos _),mul_assoc]]
  exact (h.price_raw.times (.exact_exp _)).mono (by linarith)

theorem burst_bound : LogLe (burst r₀ (p₀).jump q) (-ρ+83*y) :=
  ((h.const (by norm_num : |(4:ℝ)|≤4096)).times ((hop (ρ:=ρ)).times h.jump_price)).mono (by linarith)

theorem sample_cap : |r₀| * (p₀).price ≤ 1/64 :=
  h.small ((hop (ρ:=ρ)).times (.exact_exp (3*y))) (by linarith only [h.fast,h.yp])
    (by norm_num) (by norm_num)



theorem budget : Budget q (p₀).wait (p₀).price r₀ (p₀).drift := by
  have hw := h.minimum_wait
  refine ⟨zero_le_one.trans hw,(exp_pos _).le,(exp_pos _).le,h.sample_cap,?_,?_⟩
  · have he : (2:ℝ)^q ≤ exp q := by
      simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀
        (by norm_num : (0:ℝ) ≤ 2) (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) q
    change exp (-(8*(ρ+(q:ℝ)))/4) ≤ |exp (-ρ)| * exp (3*y) * (1/2^q)
    rw [abs_of_pos (exp_pos _),← exp_add,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [h.rp,h.yp,Nat.cast_nonneg (α:=ℝ) q]
  · have hh := ((h.const (by norm_num : |(128:ℝ)| ≤ 4096)).times
      (.exact_exp (2*ρ-8*y))).times (((hop (ρ:=ρ)).times (.exact_exp (3*y))).power 2)
    exact hh.out.trans (exp_le_one_iff.mpr (by norm_num;linarith only [h.yp]))

omit h in
theorem pace : (p₀).drift * r₀^2 = exp (-8*y) := by
  change exp (2*ρ-8*y) * exp (-ρ)^2 = _
  rw [sq,← exp_add,← exp_add]
  congr 1;ring

theorem scale_bound : 1 ≤ (p₀).scale := one_le_exp (by linarith only [h.yp] : 0 ≤ 40*y)

theorem weighted_floor : 1 ≤ (p₀).scale^q * β := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.floor
    (by positivity : 0 ≤ exp (40*y)^q))
  change 1 ≤ exp (40*y)^q * _
  rw [← exp_nat_mul,← exp_add,one_le_exp_iff]
  nlinarith only [mul_le_mul_of_nonneg_left h.large (Nat.cast_nonneg (α:=ℝ) q),
    Nat.cast_nonneg (α:=ℝ) q]


end Range
end Hubbard.Electron.Charge

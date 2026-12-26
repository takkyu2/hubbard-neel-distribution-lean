module

public import Hubbard.Convolution
public import Hubbard.Dyadic

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron XY.Square Window Finset

namespace Infrared

variable {L : ℕ} {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
local notation "X" => Site L
local notation "C" => (Fintype.card I : ℝ)
variable (ρ : Law (Config (Site L))) (tiles : I ↪ Site L) (w : J → Site L)



theorem S_contract {u : I → X} : S ρ (blend u w) ≤ S ρ u :=
  contract_second ρ Z u w

theorem S_exchange (u : I → X) : S ρ (blend u w) = S ρ (blend w u) :=
  local_abel ρ Z u w _

theorem down_double (u : I → X) (p : X) :
    S ρ (blend (two u p) w) ≤ S ρ (blend u w) := by
  have he (σ : Config X) (x) :
      Window.block (Z σ) (blend (two u p) w) x =
      Window.block (Z σ) (two (blend u w) p) x := by
    rw [block_blend,block_two,block_two,block_blend,block_blend]
  let v (a : Bool) := if a then p else 0
  have ht : two (blend u w) p = blend (blend u w) v := rfl
  simp only [S,he,ht]
  exact S_contract ρ v

theorem shifted_pair (z : X) :
    ρ.E (fun σ => avg fun x => Window.block (Z σ) tiles x *
      Window.block (Z σ) tiles (x+z)) = K ρ tiles z := by
  simp only [K,kernel,avg_eq,div_eq_mul_inv,Law.mul_right,XY.volume]

theorem blend_pair :
    ρ.E (fun σ => avg fun x => Window.block (Z σ) tiles x *
      Window.block (Z σ) (blend w tiles) x) = avg (fun i => K ρ tiles (w i)) := by
  simp_rw [block_blend w]
  let F (σ : Config X) := Window.block (Z σ) tiles
  have hh (σ : Config X) : avg (fun x => F σ x * Window.block (F σ) w x) =
      avg (fun j => avg fun x => F σ x * F σ (x+w j)) := by
    unfold Window.block
    simp only [avg,← Law.mul]
    exact avg_switch (Law.uniform X) (fun x j => F σ x * F σ (x+w j))
  change ρ.E (fun σ => avg fun x => F σ x * Window.block (F σ) w x) = _
  simp_rw [hh]
  rw [avg_switch]
  exact congrArg avg (funext fun j => shifted_pair _ _ _)

theorem cross_small :
    S ρ tiles - S ρ (blend tiles w) ≤ 2*(S ρ tiles - avg (fun j => K ρ tiles (w j))) := by
  rw [S_exchange,← blend_pair]
  let F (σ : Config X) := Window.block (Z σ) tiles
  let H (σ : Config X) := Window.block (Z σ) (blend w tiles)
  have hp : 0 ≤ ρ.E (fun σ => avg fun x => (F σ x-H σ x)^2) := by
    rw [← ρ.const 0]
    exact ρ.mon fun σ => ((Law.uniform _).const 0).symm.trans_le
      ((Law.uniform _).mon fun x => sq_nonneg _)
  have hf (a b : ℝ) : (a-b)^2 = a^2 - 2*(a*b) + b^2 := by ring
  simp only [hf,avg,Law.add,Law.sub,Law.mul,F,H] at hp
  unfold S avg
  linarith only [hp]



variable {ρ} {y : ℝ} (h : ShiftBound ρ y)

include h in
theorem cross_at {b : ℕ} (hw : Fit w b b) (hy : 0 ≤ y) :
    S ρ tiles - S ρ (blend tiles w) ≤ 40*(b:ℝ)*(1/C+y) := by
  have ha (j : J) : K ρ tiles 0 - K ρ tiles (w j) ≤ 20*(b:ℝ)*(1/C+y) := by
    let z := w j
    have h₁ := walk tiles h 0 false z.1.val
    have h₂ := walk tiles h (z.1.val • project L (step false)) true z.2.val
    rw [zero_add] at h₁
    rw [coordinates z] at h₂
    have hx : (z.1.val:ℝ) + z.2.val ≤ 2 * b := by
      exact_mod_cast (show (w j).1.val + (w j).2.val ≤ 2*b by have := hw j; omega)
    change K ρ tiles 0 - K ρ tiles z ≤ _
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hx
      (show 0 ≤ 10*(1/C+y) by positivity)]
  have hh := (Law.uniform J).mon (show (fun j => K ρ tiles 0 - K ρ tiles (w j)) ≤
      (fun _ => 20*(b:ℝ)*(1/C+y)) from ha)
  rw [Law.sub,Law.const,Law.const,K_zero] at hh
  have ht := cross_small ρ tiles w
  unfold avg at ht
  linarith only [ht,hh]

include h in
theorem next_square {m : ℕ} (hm : m+m ≤ L+3) (hi : Fit tiles m m) :
    ∃ t : (I × Bool) × Bool ↪ X, Fit t (m+m) (m+m) ∧
    S ρ tiles - S ρ t ≤ m * (10 * (1/C + y)) ∧
    S ρ (blend t w) ≤ S ρ (blend tiles w) := by
  obtain ⟨v,hv,hf⟩ := grow tiles false (n:=m) hm hi
  obtain ⟨t,ht,hg⟩ := grow v true (n:=m+m) hm (fun i => (hf i).symm)
  refine ⟨t,fun i => (hg i).symm,?_,?_⟩
  · have ha := enlarge tiles h false m
    have hb := enlarge v h true m
    rw [← hv] at ha
    rw [← ht,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at hb
    have hc : 1/(C*2) ≤ 1/C :=
      one_div_le_one_div_of_le card_pos (by linarith only [show 0 < C from card_pos])
    linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) m)]
  rw [ht]
  refine (down_double ρ w _ _).trans ?_
  rw [hv]
  exact down_double ρ w _ _

private theorem cross_finish {m b t : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (hl : m ≤ b) (hb : b ≤ m+m) :
    40*b*(1/m^2+t) ≤ 80/m + 10*(5*b-m)*t := by
  have he : 40*b*(1/m^2) ≤ 80/m := by field_simp; linarith only [hb]
  linarith only [he,mul_le_mul_of_nonneg_right hl ht]

private theorem cross_step {m b v z r t : ℝ} (hm : 0 < m)
    (h₁ : v-z ≤ m*(10*(1/m^2+t)))
    (h₂ : z-r ≤ 80/(m+m) + 10*(5*b-(m+m))*t) :
    v-r ≤ 80/m + 10*(5*b-m)*t := by
  have he : m*(10*(1/m^2+t)) + (80/(m+m) + 10*(5*b-(m+m))*t) =
      50/m + 10*(5*b-m)*t := by field_simp; ring
  linarith only [h₁,h₂,he,div_le_div_of_nonneg_right (show (50:ℝ) ≤ 80 by norm_num) hm.le]



include h in
theorem blend_aux (hy : 0 ≤ y) {m b : ℕ} (hm : 0 < m) (hl : m ≤ b) (hb : b ≤ L+3)
    (hi : Fit tiles m m) (hc : Fintype.card I = m^2) (hw : Fit w b b)
    (fuel : ℕ) (hf : b ≤ m+fuel) :
    S ρ tiles - S ρ (blend tiles w) ≤ 80/(m:ℝ) + 10*(5*b-m)*y := by
  induction fuel generalizing m I with
  | zero =>
    have hz := cross_at tiles w h hw hy
    rw [hc,Nat.cast_pow] at hz
    exact hz.trans (cross_finish (by positivity) hy (by exact_mod_cast hl)
      (by exact_mod_cast (show b ≤ m+m by omega)))
  | succ n ih =>
    by_cases hh : m+m ≤ b
    · obtain ⟨t,ht,he,hd⟩ := next_square tiles w h (hh.trans hb) hi
      have hcard : Fintype.card ((I × Bool) × Bool) = (m+m)^2 := by
        rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,hc]
        ring
      have hv := ih t (by omega) hh ht hcard (by omega)
      rw [hc,Nat.cast_pow] at he
      rw [Nat.cast_add] at hv
      exact cross_step (by positivity) he ((sub_le_sub_left hd _).trans hv)
    have hz := cross_at tiles w h hw hy
    rw [hc,Nat.cast_pow] at hz
    exact hz.trans (cross_finish (by positivity) hy (by exact_mod_cast hl)
      (by exact_mod_cast (show b ≤ m+m by omega)))

include h in
theorem blend_bound (hy : 0 ≤ y) {m b : ℕ} (hm : 0 < m) (hl : m ≤ b) (hb : b ≤ L+3)
    (hi : Fit tiles m m) (hc : Fintype.card I = m^2) (hw : Fit w b b) :
    S ρ tiles - S ρ (blend tiles w) ≤ 80/(m:ℝ) + 50*b*y := by
  have ht := blend_aux tiles w h hy hm hl hb hi hc hw b (by omega)
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hy]

end Infrared
end Hubbard

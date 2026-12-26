module

public import Hubbard.DeepTime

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



theorem error_bound : LogLe ((p₀).error r₀) (-ρ-q) := by
  have h₁ := (h.const (by norm_num : |(4:ℝ)|≤4096)).times ((hop (ρ:=ρ)).times h.price_raw)
  refine (LogLe.exact_exp (-(8*(ρ+(q:ℝ)))/4)).plus (h₁.power q) h.two ?_ ?_
  · linarith only [h.deep,h.fast,h.yp]
  have h₂ : (2:ℝ) ≤ q := by exact_mod_cast h.q2
  have h₃ : 0 ≤ ρ-3*y-1 := by linarith only [h.fast,h.large]
  linarith only [mul_le_mul_of_nonneg_right h₂ h₃,h.large,h.fast]

theorem memory : Window (p₀).wait r₀ (p₀).jump ((p₀).error r₀) q := by
  refine ⟨h.budget.buffer,?_,?_,h.q2,?_⟩
  · rw [jump_eq,one_le_exp_iff];linarith only [h.yp]
  · have := price_nonneg 24 q
    simp only [Timing.error,loss,schedule]
    positivity
  exact h.small ((hop (ρ:=ρ)).times h.jump_price) (by linarith only [h.fast,h.yp])
    (by norm_num) (by norm_num)

theorem rapid : exp (-(p₀).wait) ≤ burst r₀ (p₀).jump q := by
  have hj := h.memory.scale
  have ht : exp (-(p₀).wait) ≤ exp (-ρ) := by
    rw [exp_le_exp,neg_le_neg_iff]
    change ρ ≤ 8*(ρ+(q:ℝ))
    linarith only [h.rp,Nat.cast_nonneg (α:=ℝ) q]
  refine ht.trans ?_
  rw [burst,abs_of_pos (exp_pos _),price,abs_of_pos (by linarith : 0 < 24*(p₀).jump)]
  have hp : 1 ≤ (12+24*(q:ℝ)) * (24*(p₀).jump) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [Nat.cast_nonneg (α:=ℝ) q]) (by linarith)
  exact (le_mul_of_one_le_right (exp_pos _).le hp).trans
    (le_mul_of_one_le_left (mul_nonneg (exp_pos _).le (zero_le_one.trans hp)) (by norm_num))



theorem support_cost (hn : n < q) :
    32*(((Halo.grow Y (n+q)).card+2*q:ℕ):ℝ) ≤ (p₀).price := by
  push_cast
  have h₁ := h.card (Halo.grow_mono Y (by omega : n+q ≤ 5*q))
  have hu : LogLe (((Halo.grow Y (n+q)).card:ℝ)+2*q) (2*y) := by
    apply LogLe.of_nonneg (by positivity)
    rw [two_mul y,exp_add]
    nlinarith only [h₁.out,h.depth,h.margin]
  exact (((h.const (by norm_num : |(32:ℝ)|≤4096)).times hu).mono
    (by linarith : y+2*y ≤ 3*y)).out

theorem flash_width : 2*(p₀).flash ≤ (p₀).wait := by
  exact ((h.const (by norm_num : |(2:ℝ)|≤4096)).times (.exact_exp (-3*y))).out.trans
    ((exp_le_one_iff.mpr (by linarith only [h.yp])).trans h.minimum_wait)

theorem flash_cost (hn : n < q) :
    2*(p₀).flash * kickCost (Halo.grow Y (n+q+1)) r₀ ≤ 1 := by
  have h₁ := (h.card (Halo.grow_mono Y (by omega : n+q+1 ≤ 5*q))).out
  have h₂ : |r₀| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff];exact neg_nonpos.mpr h.rp.le
  have hh : 2*kickCost (Halo.grow Y (n+q+1)) r₀ ≤ exp (2*y) := by
    unfold kickCost
    have h₃ := mul_le_mul_of_nonneg_left h₂
      (Nat.cast_nonneg (α:=ℝ) (Halo.grow Y (n+q+1)).card)
    rw [two_mul y,exp_add]
    nlinarith only [h₃,h₁,h.margin]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos (-3*y)).le).trans ?_
  change exp (2*y)*exp (-3*y) ≤ 1
  rw [← exp_add,exp_le_one_iff]
  linarith only [h.yp]


end Range
end Hubbard.Electron.Charge

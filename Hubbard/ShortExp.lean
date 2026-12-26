module

public import Hubbard.ShortFrame

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}
variable {Z : Finset X}
open Support
variable {r e t u : ℝ}
variable {H Q : Operator X}
variable {p q w : Stamp} {L R : Sheet I X}
variable {C : ℝ} {z : I → ℂ}
local notation "Γ" => globalSign X
variable {U V : I × Face → Operator X} {x : ℂ} {N : ℝ}
    {ℓ : Operator X →L[ℝ] ℝ}
namespace Exterior
variable {D : Exterior Λ H Y I}
open Set
variable {l m : ℝ → Sheet I X} {A₀ A₁ : Operator X}
    {g : ℝ → Operator X} {s : ℝ}
variable {T : ℝ} {W : Operator X →L[ℝ] ℝ}

variable {τ : Timing} {k : ℕ} {f : Stamp} {J : Sheet I X}

theorem power_entry (h : Entry Λ A a) (n : ℕ) : Entry Λ (A^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact Entry.one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem exp_tail (ha : 0 < a) (hw : a ≤ 1) (h : ∀ n : ℕ, 2 ≤ n → ‖W (A^n)‖ ≤ a^n) :
    W (exp A) ≤ W 1 + W A + a^2 := by
  have hf := (hasSum_nat_add_iff' 2).mpr ((expSeries_hasSum_exp (𝕂:=ℝ) A).mapL W)
  have hg := (hasSum_nat_add_iff' 2).mpr (expSeries_hasSum_exp (𝕂:=ℝ) a)
  simp only [expSeries_apply_eq,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,
    inv_one,map_smul,smul_eq_mul,← Real.exp_eq_exp_ℝ] at hf hg
  have hx := hasSum_le (fun n => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (h (n+2) (by omega))) (by positivity)) hf hg
  have hy := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
    (show |a| ≤ 1 by rw [abs_of_pos ha];exact hw))
  linarith

theorem FrameAt.exponential (h : FrameAt D τ L R) (he : Entry Λ A b)
    (hz : Protect (spinOrder X) D.Z A) (hb : 1 ≤ b)
    (ht : 0 < t) (hs : D.s = t*b) (hw : t*b ≤ 1)
    (hA : atGap D.z D.size D.ℓ L R A ≤ b * (D.gap + t)) :
    atGap D.z D.size D.ℓ L R (exp (t • A)) ≤ Real.exp (3*(t*b)^2) := by
  have hp : 0 < t*b := mul_pos ht (zero_lt_one.trans_le hb)
  have hc : Entry Λ (t • A) (t*b) := by simpa only [abs_of_pos ht] using he.rsmul t
  have hd : Protect (spinOrder X) D.Z (t • A) :=
    fun i hi s k => (hz i hi s k).smul_left _
  have h₁ := exp_tail (W:=atGap D.z D.size D.ℓ L R) hp hw
    (fun n _ => h.price (power_entry hc n) (pow_pos hp n)
      (fun i hi s k => (hd i hi s k).pow_left n))
  rw [map_smul,smul_eq_mul,h.identity] at h₁
  have hg : (t*b)*D.gap = 1 + (t*b)^2/2 - D.value := by
    rw [← hs,gap,mul_div_cancel₀ _ D.step.ne']
  have h₂ := mul_le_mul_of_nonneg_left hA ht.le
  rw [← mul_assoc,mul_add,hg] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right ht.le hb) hp.le
  exact le_trans (by nlinarith only [h₁,h₂,h₃,sq_nonneg (t*b)]) (Real.add_one_le_exp _)

end Exterior

end Branch
end Record
end Hubbard.Electron

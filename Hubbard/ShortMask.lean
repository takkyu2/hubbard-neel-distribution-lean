module

public import Hubbard.MaskCosts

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

open Cube.Polynomial
variable {δ θ ξ α η : ℝ} {k m n : ℕ}

theorem part_add (x : ℂ) (A B : Operator X) :
    part x (A+B) = part x A + part x B := by
  simp only [part,map_add,smul_add]
  abel

theorem part_smul (x y : ℂ) (A : Operator X) :
    part x (y • A) = part (x*y) A := by
  simp only [part,cc_smul,map_mul,smul_smul]

theorem part_real (x : ℂ) (a : ℝ) (A : Operator X) :
    part (a • x) A = a • part x A := by
  simp only [part,← Complex.coe_smul,smul_eq_mul,map_mul,Complex.conj_ofReal,
    smul_add,smul_smul]
  module

theorem ShortSum.word_norm {n : ℕ} (hw : Current.Walk Λ (↑Y) i j n) (hn : n ≤ d)
    (x : ℂ) (ha : Charge.Mask.Product Y A) :
    ShortSum Λ Y d (part x (Current.twist (spinOrder X) i j * A)) ‖x‖ := by
  by_cases hz : x = 0
  · subst x
    simp only [part,map_zero,zero_smul,add_zero,smul_zero,norm_zero]
    exact .zero
  have hx : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hh := (ShortSum.word hx hw hn (Charge.Mask.Product.one _) ha).scale ‖x‖
  rw [one_mul,← part_real,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz),mul_one,
    abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

theorem MaskCost.attach (h : MaskCost Y A a) (hw : Current.Walk Λ (↑Y) i j n)
    (hn : n ≤ d) (x : ℂ) :
    ShortSum Λ Y d (part x (Current.twist (spinOrder X) i j * A)) (‖x‖*a) := by
  induction h generalizing x with
  | basic ha => rw [mul_one];exact ShortSum.word_norm hw hn x ha
  | scale _ z ih =>
    rw [Matrix.mul_smul,part_smul,← mul_assoc,← norm_mul]
    exact ih (x*z)
  | add _ _ ih ig =>
    rw [mul_add,part_add,mul_add]
    exact (ih x).add (ig x)
  | mono _ ha ih => exact (ih x).raise (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

def componentWeight (im : Bool) : ℂ := if im then -Complex.I else 1

theorem MaskCost.component (h : MaskCost Y A a) (hw : Current.Walk Λ (↑Y) i j n)
    (hn : n ≤ d) (he : cc A = Aᴴ) (im : Bool) :
    ShortSum Λ Y d (Complex.I • (Current.twist (spinOrder X) i j * Cube.component im A)) a := by
  have hh := h.attach hw hn (componentWeight im)
  rw [show ‖componentWeight im‖ = 1 by cases im <;> simp [componentWeight],one_mul] at hh
  refine Eq.mp (congrArg (fun P => ShortSum Λ Y d P a) ?_) hh
  rw [part,map_mul,cc_twist,he]
  cases im <;> simp only [componentWeight,Cube.component,ite_true,ite_false,Bool.false_eq_true,
    map_neg,Complex.conj_I,map_one,mul_smul_comm,mul_sub,mul_add] <;> module

end Exterior

end Branch
end Record
end Hubbard.Electron

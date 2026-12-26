module

public import Hubbard.ExtendMarks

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

def view (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ) :
    (I × Face → Operator X) →L[ℝ] ℝ :=
  N⁻¹ • ℓ.comp (((Complex.I/2) •
    (x • average (B:=Operator X) (select (some true) z) +
     conj x • average (select (some false) z))).restrictScalars ℝ)

theorem view_apply (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U : I × Face → Operator X) :
    view z x N ℓ U = ℓ ((Complex.I/2) • (x • average z (fun i => U (i,some true)) +
      conj x • average z (fun i => U (i,some false)))) / N := by
  rw [← average_select (some true) z U,← average_select (some false) z U,div_eq_inv_mul]
  rfl

def insertAt (I : Type) (A : Operator X) : I × Face → Operator X := fun i => imageAt A i.2

omit [Fintype I] in
theorem insertAt_add (A B : Operator X) : insertAt I (A+B) = insertAt I A + insertAt I B := by
  funext ⟨i,b⟩
  cases b with
  | none => simp [insertAt,imageAt]
  | some b => cases b <;> simp [insertAt,imageAt]

omit [Fintype I] in
theorem insertAt_smul (A : Operator X) (t : ℝ) : insertAt I (t • A) = t • insertAt I A := by
  funext ⟨i,b⟩
  cases b with
  | none => simp [insertAt,imageAt]
  | some b => cases b <;> simp [insertAt,imageAt,cc_rsmul]

def insertMap (I X : Type) [Fintype I] [Fintype X] :
    Operator X →L[ℝ] (I × Face → Operator X) :=
  LinearMap.toContinuousLinearMap
    { toFun := insertAt I
      map_add' := insertAt_add
      map_smul' := fun a A => insertAt_smul A a }

def observe (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U V : I × Face → Operator X) : Operator X →L[ℝ] ℝ :=
  (view z x N ℓ).comp ((ContinuousLinearMap.mulLeftRight ℝ _ U V).comp (insertMap I X))

theorem observe_apply (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U V : I × Face → Operator X) (A : Operator X) :
    observe z x N ℓ U V A = view z x N ℓ (U * insertAt I A * V) := rfl

theorem observe_eval (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U V : I × Face → Operator X) (A : Operator X) :
    observe z x N ℓ U V A =
      ℓ ((Complex.I/2) • (x • average z (fun i => U (i,some true) * A * V (i,some true)) +
      conj x • average z (fun i => U (i,some false) * cc A * V (i,some false)))) / N := by
  rw [observe_apply,view_apply]
  rfl

theorem observe_scalar (z : I → ℂ) (x y : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U V : I × Face → Operator X) :
    observe z x N ℓ U V (y • 1) = view z (x*y) N ℓ (U*V) := by
  rw [observe_eval,view_apply]
  simp only [cc_smul,map_one,Matrix.mul_smul,Matrix.smul_mul,mul_one,Pi.mul_apply,
    average_apply,Finset.smul_sum,smul_smul,map_mul]
  simp only [mul_comm (z _) y,mul_comm (z _) (conj y),mul_assoc]

theorem observe_bound (hx : ‖x‖ ≤ 1) (hN : 0 < N)
    (hl : ∀ A, ‖ℓ A‖ ≤ ‖A‖)
    (hp : ‖average z (fun i => U (i,some true) * A * V (i,some true))‖ ≤ N)
    (hm : ‖average z (fun i => U (i,some false) * cc A * V (i,some false))‖ ≤ N) :
    ‖observe z x N ℓ U V A‖ ≤ 1 := by
  rw [observe_eval,norm_div,Real.norm_of_nonneg hN.le,div_le_iff₀ hN,one_mul]
  apply (hl _).trans
  rw [norm_smul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [norm_smul,norm_smul,RCLike.norm_conj]
  linarith only [(mul_le_of_le_one_left (norm_nonneg _) hx).trans hp,
    (mul_le_of_le_one_left (norm_nonneg _) hx).trans hm]

end Branch
end Record
end Hubbard.Electron

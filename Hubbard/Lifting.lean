module

public import Hubbard.Grid
public import Hubbard.Records

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {A B C E : Channel M} {H K : Operator M}

def lifted (A : Channel M) : Operator M :=
  LinearMap.toMatrix' (R := ℂ) {
    toFun := fun ψ => ket (A (coeff ψ))
    map_add' := fun ψ φ => by rw [coeff_add,map_add];rfl
    map_smul' := fun z ψ => by rw [coeff_smul,map_smul];rfl }

theorem lifted_apply (A : Channel M) (ψ : Ket M) :
    coeff (lifted A *ᵥ ψ) = A (coeff ψ) := by
  rw [lifted,LinearMap.toMatrix'_mulVec]
  rfl

theorem lifted_eq {A : Channel M} {H : Operator M}
    (h : ∀ ψ, coeff (H *ᵥ ψ) = A (coeff ψ)) : lifted A = H := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  exact coeff_injective ((lifted_apply A ψ).trans (h ψ).symm)

@[simp] theorem lifted_one : lifted (1 : Channel M) = 1 :=
  lifted_eq (fun _ => by rw [Matrix.one_mulVec];rfl)

@[simp] theorem lifted_add (A B : Channel M) : lifted (A+B) = lifted A + lifted B :=
  lifted_eq (fun _ => by rw [Matrix.add_mulVec,coeff_add,lifted_apply,lifted_apply];rfl)

@[simp] theorem lifted_smul (z : ℂ) (A : Channel M) : lifted (z • A) = z • lifted A :=
  lifted_eq (fun _ => by rw [Matrix.smul_mulVec,coeff_smul,lifted_apply];rfl)

@[simp] theorem lifted_mul (A B : Channel M) : lifted (A*B) = lifted A * lifted B :=
  lifted_eq (fun _ => by rw [← Matrix.mulVec_mulVec,lifted_apply,lifted_apply];rfl)

@[simp] theorem lifted_pow (A : Channel M) (n : ℕ) : lifted (A^n) = (lifted A)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,lifted_mul,ih]

@[simp] theorem lifted_amp (P : Op M) : lifted (amp P) = cp P :=
  lifted_eq (fun ψ => cp_apply P ψ)

def overlap (H : Operator M) := (ev (ket 1) H).re

theorem val_lifted (A : Channel M) : val A 1 = ev (ket 1) (lifted A) := by
  have h := coeff_inner (ket (1:Op M)) (lifted A *ᵥ ket 1)
  rw [lifted_apply,coeff_ket,Matrix.conjTranspose_one,one_mul] at h
  exact h

theorem cost_lifted (A : Channel M) : cost A = Real.log (overlap (lifted A)) := by
  rw [cost,val_lifted,overlap]

theorem overlap_cp (P : Op M) : overlap (cp P) = mass (ket P) := by
  rw [← lifted_amp,overlap,← val_lifted,val,amp_apply,mul_one,Matrix.trace_mul_comm,
    ← hs_mass,coeff_ket]
  rfl

theorem overlap_add (H K : Operator M) : overlap (H+K) = overlap H + overlap K := by
  rw [overlap,ev_add,Complex.add_re];rfl

theorem overlap_smul (s : ℝ) (H : Operator M) : overlap ((s:ℂ) • H) = s * overlap H := by
  rw [overlap,ev_smul,Complex.re_ofReal_mul];rfl

theorem overlap_continuous : Continuous (overlap (M := M)) :=
  by unfold overlap ev; fun_prop

end Transverse
end Hubbard

module

public import Hubbard.Paths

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

/-- An amplitude may carry two different spin-sector operators. -/
def twoLeg (A B : Op X) : Operator X :=
  Matrix.of fun σ τ =>
    A (fun i => σ (i,true)) (fun i => τ (i,true)) *
    conj (B (fun i => σ (i,false)) (fun i => τ (i,false)))

omit [Fintype X] in
theorem twoLeg_self (A : Op X) : twoLeg A A = cp A := rfl

theorem twoLeg_apply (A B : Op X) (ψ : Ket X) :
    coeff (twoLeg A B *ᵥ ψ) = A * coeff ψ * Bᴴ := by
  ext σ τ : 1
  rw [coeff_apply,Matrix.mulVec,dotProduct,← (duoEquiv X).sum_comp,Fintype.sum_prod_type,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.conjTranspose_apply,Complex.star_def,
    coeff_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (A σ j * conj (B τ i)) * ψ (duo j i) = A σ j * ψ (duo j i) * conj (B τ i)
  ring

theorem twoLeg_mul (A B C D : Op X) :
    twoLeg (A*C) (B*D) = twoLeg A B * twoLeg C D := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [← Matrix.mulVec_mulVec,twoLeg_apply,twoLeg_apply,twoLeg_apply,Matrix.conjTranspose_mul]
  simp only [mul_assoc]

omit [Fintype X] in
theorem twoLeg_smul (z w : ℂ) (A B : Op X) :
    twoLeg (z • A) (w • B) = (z * conj w) • twoLeg A B := by
  apply Matrix.ext
  intro σ τ
  simp only [twoLeg, Matrix.of_apply,Matrix.smul_apply, smul_eq_mul,map_mul]
  ring

variable {J : Type} [Fintype J]

def coupled (T S : J → Op X) (w : J → ℂ) : Operator X :=
  ∑ j, w j • twoLeg (T j) (S j)

omit [Fintype X] in
theorem coupled_diag (T : J → Op X) (w : J → ℂ) :
    coupled T T w = paths T w := rfl

theorem coupled_inner (T S : J → Op X) (w : J → ℂ) (φ ψ : Ket X) :
    inner ℂ (Bound.vector φ) (Bound.vector (coupled T S w *ᵥ ψ)) =
      ∑ j, w j * ((coeff φ)ᴴ * (T j * coeff ψ * (S j)ᴴ)).trace := by
  have he := coeff_inner φ (coupled T S w *ᵥ ψ)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  refine he.symm.trans ?_
  simp only [coupled,Matrix.sum_mulVec,coeff_sum,Matrix.smul_mulVec,coeff_smul,twoLeg_apply,
    Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

theorem through_plain {T : J → Op X} {a : ℝ} (h : ‖plain T‖ ≤ a) :
    Through (Reflection.transfer T (fun _ => 1)) a := by
  intro A B
  apply (paths_through T _ A B).trans
  have hsq (Y : Op X) : 0 ≤ hsSq Y := by
    rw [← coeff_ket Y,hs_mass,← Bound.vec_mass]
    exact sq_nonneg _
  exact mul_le_mul_of_nonneg_right h (add_nonneg (hsq _) (hsq _))

theorem op_contract {D : Operator X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ φ ψ : Ket X, 2 * ‖inner ℂ (Bound.vector φ) (Bound.vector (D *ᵥ ψ))‖ ≤
      c * (mass φ + mass ψ)) : ‖D‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro ψ hn
  let η := Bound.vector (D *ᵥ ψ.ofLp)
  change ‖η‖ ≤ c
  by_cases h0 : ‖η‖ = 0
  · rwa [h0]
  let φ : EuclideanSpace ℂ (Config (Mode X)) := ((‖η‖:ℂ)⁻¹) • η
  have hφ : ‖φ‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ h0]
  have hp := h φ.ofLp ψ.ofLp
  rw [← Bound.vec_mass,← Bound.vec_mass] at hp
  change 2 * ‖inner ℂ φ η‖ ≤ c * (‖φ‖^2 + ‖ψ‖^2) at hp
  have he : ‖inner ℂ φ η‖ = ‖η‖ := by
    rw [show φ = ((‖η‖:ℂ)⁻¹) • η from rfl,inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,
      RCLike.norm_conj,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      RCLike.norm_ofReal,abs_norm,sq,inv_mul_cancel_left₀ h0]
  rw [he,hφ,hn] at hp
  linarith

end Record
end Hubbard.Electron

module

public import Hubbard.BlockPhase
public import Hubbard.OperatorNorm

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


/-- Single-path action on the coefficient matrices. -/
def cp (A : Op X) : Operator X :=
  Matrix.of fun σ τ =>
    A (fun i => σ (i,true)) (fun i => τ (i,true)) *
    conj (A (fun i => σ (i,false)) (fun i => τ (i,false)))

theorem cp_apply (A : Op X) (ψ : Ket X) :
    coeff (cp A *ᵥ ψ) = A * coeff ψ * Aᴴ := by
  ext σ τ : 1
  rw [coeff_apply,Matrix.mulVec,dotProduct,← (duoEquiv X).sum_comp,Fintype.sum_prod_type,
    Matrix.mul_apply]
  simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.conjTranspose_apply,Complex.star_def,
    coeff_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (A σ j * conj (A τ i)) * ψ (duo j i) = A σ j * ψ (duo j i) * conj (A τ i)
  ring


theorem cp_one : cp (1 : Op X) = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [cp_apply,Matrix.conjTranspose_one,one_mul,mul_one,Matrix.one_mulVec]

theorem cp_mul (A B : Op X) : cp (A*B) = cp A * cp B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [← Matrix.mulVec_mulVec,cp_apply,cp_apply,cp_apply,Matrix.conjTranspose_mul]
  simp only [mul_assoc]

variable {J : Type} [Fintype J]

def paths (T : J → Op X) (w : J → ℂ) : Operator X := ∑ j, w j • cp (T j)
def plain (T : J → Op X) := paths T fun _ => 1

theorem paths_apply (T : J → Op X) (w : J → ℂ) (ψ : Ket X) :
    coeff (paths T w *ᵥ ψ) = Reflection.transfer T w (coeff ψ) := by
  simp only [paths,Matrix.sum_mulVec,coeff_sum,Matrix.smul_mulVec,coeff_smul,cp_apply,Reflection.transfer]

theorem hs_mass (ψ : Ket X) : hsSq (coeff ψ) = mass ψ := by
  have h := coeff_inner ψ ((1 : Operator X) *ᵥ ψ)
  change _ = ev ψ 1 at h
  rw [Matrix.one_mulVec,ev_one] at h
  rw [hsSq,h,Complex.ofReal_re]


theorem paths_inner (T : J → Op X) (w : J → ℂ) (φ ψ : Ket X) :
    ((coeff φ)ᴴ * Reflection.transfer T w (coeff ψ)).trace =
      inner ℂ (Bound.vector φ) (Bound.vector (paths T w *ᵥ ψ)) := by
  rw [← paths_apply,coeff_inner,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

theorem paths_through (T : J → Op X) (w : J → ℂ) :
    Through (Reflection.transfer T w) ‖paths T w‖ := by
  intro A B
  have h := paths_inner T w (ket A) (ket B)
  have hm (Y : Op X) : hsSq Y = ‖Bound.vector (ket Y)‖^2 := by
    rw [Bound.vec_mass,← hs_mass,coeff_ket]
  rw [coeff_ket,coeff_ket] at h
  rw [h,hm,hm]
  have he := (norm_inner_le_norm (𝕜:=ℂ) (Bound.vector (ket A))
    (Bound.vector (paths T w *ᵥ ket B))).trans
    (mul_le_mul_of_nonneg_left (Bound.vec_mul _ _) (norm_nonneg _))
  linarith only [he,mul_nonneg (norm_nonneg (paths T w))
    (sq_nonneg (‖Bound.vector (ket A)‖ - ‖Bound.vector (ket B)‖))]

theorem norm_of_through {T : J → Op X} {w : J → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : Through (Reflection.transfer T w) c) : ‖paths T w‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro ψ hn
  let η := Bound.vector (paths T w *ᵥ ψ.ofLp)
  change ‖η‖ ≤ c
  by_cases h0 : ‖η‖ = 0
  · rwa [h0]
  let φ : EuclideanSpace ℂ (Config (Mode X)) := ((‖η‖:ℂ)⁻¹) • η
  have hφ : ‖φ‖ = 1 := by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ h0]
  have hp := h (coeff φ.ofLp) (coeff ψ.ofLp)
  rw [paths_inner,hs_mass,hs_mass,← Bound.vec_mass,← Bound.vec_mass] at hp
  change 2 * ‖inner ℂ φ η‖ ≤ c * (‖φ‖^2 + ‖ψ‖^2) at hp
  have he : ‖inner ℂ φ η‖ = ‖η‖ := by
    rw [show φ = ((‖η‖:ℂ)⁻¹) • η from rfl,inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,
      RCLike.norm_conj,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      RCLike.norm_ofReal,abs_norm,sq,inv_mul_cancel_left₀ h0]
  rw [he,hφ,hn] at hp
  linarith

theorem phase_contraction (T : J → Op X) {w : J → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖paths T w‖ ≤ ‖plain T‖ :=
  norm_of_through (norm_nonneg _) (transfer_phase T (paths_through T _) hw)


def history (T : J → Op X) : (n : ℕ) → (Fin n → J) → Op X
  | 0, _ => 1
  | n+1, f => T (f 0) * history T n (fun i => f i.succ)

omit [Fintype X] in
theorem plain_eq (T : J → Op X) : plain T = ∑ j, cp (T j) := by
  simp only [plain,paths,one_smul]

theorem plain_history (T : J → Op X) (n : ℕ) :
    plain (history T n) = (plain T)^n := by
  induction n with
  | zero => simp [plain_eq,history,cp_one]
  | succ n ih =>
    rw [pow_succ',← ih,plain_eq,plain_eq,plain_eq]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => J)).sum_comp
        (fun f => cp (history T (n+1) f)),Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    change cp (history T _ (Fin.cons j f)) = _
    simp only [history,Fin.cons_zero,Fin.cons_succ,cp_mul]

theorem phase_history (T : J → Op X) {n : ℕ} {w : (Fin n → J) → ℂ}
    (hw : ∀ f, ‖w f‖ ≤ 1) : ‖paths (history T n) w‖ ≤ ‖plain T ^ n‖ := by
  rw [← plain_history]
  exact phase_contraction _ hw

end Record
end Hubbard.Electron

module

public import Hubbard.Lifting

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

inductive Mixture : Operator M → Prop where
  | pure (P : Op M) : Mixture (cp P)
  | add {H K : Operator M} : Mixture H → Mixture K → Mixture (H+K)

theorem Mixture.mul (h : Mixture H) (k : Mixture K) : Mixture (H*K) := by
  induction h with
  | add _ _ i j => rw [add_mul]; exact i.add j
  | pure P =>
    induction k with
    | add _ _ i j => rw [mul_add]; exact i.add j
    | pure Q => rw [← cp_mul]; exact .pure _

theorem Mixture.pow (h : Mixture H) (n : ℕ) : Mixture (H^n) := by
  induction n with
  | zero => rw [pow_zero,← cp_one]; exact .pure _
  | succ n ih => rw [pow_succ];exact ih.mul h

theorem Mixture.increment (P : Op M) {r : ℝ} (hr : 0 ≤ r) :
    Mixture (1 + (r:ℂ) • cp P) := by
  rw [← cp_scaled _ _ hr,← cp_one]
  exact .add (.pure _) (.pure _)

theorem cp_homogeneous (P : Op M) (z : ℂ) : cp (z • P) = (‖z‖^2:ℝ) • cp P := by
  rw [← Complex.coe_smul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [cp_apply,Matrix.smul_mulVec,coeff_smul,cp_apply,Matrix.conjTranspose_smul,
    Complex.star_def,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm]

theorem cp_bound (M : Type) [Fintype M] :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ P : Op M, ‖cp P‖ ≤ c * overlap (cp P) := by
  have hc : Continuous fun ψ : Ket M => ‖cp (coeff ψ)‖ := by
    apply Continuous.norm
    apply continuous_matrix
    intro i j
    simp only [cp,Matrix.of_apply,coeff_apply]
    fun_prop
  obtain ⟨c,hc⟩ := (unit_compact (Mode M)).bddAbove_image hc.continuousOn
  refine ⟨max 1 c,le_max_left _ _,fun P => ?_⟩
  rw [overlap_cp]
  by_cases hn : ket P = 0
  · have hp : P = 0 := congrArg coeff hn
    have hz : cp (0 : Op M) = 0 := by ext; simp [cp]
    rw [hp,hz]
    exact (norm_zero.le.trans (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (mass_nonneg _)))
  obtain ⟨z,hz⟩ := normalize_wave _ (mass_pos hn)
  have hl : ‖cp (coeff (z • ket P))‖ ≤ c := hc ⟨_,hz,rfl⟩
  rw [coeff_smul,coeff_ket,cp_homogeneous,norm_smul,Real.norm_of_nonneg (sq_nonneg _)] at hl
  rw [mass_smul] at hz
  calc
    _ = ‖z‖ ^ 2 * ‖cp P‖ * mass (ket P) := by rw [mul_right_comm,hz,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hl.trans (le_max_right _ _)) (mass_nonneg _)

theorem mixture_bound (M : Type) [Fintype M] :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ H : Operator M, Mixture H → ‖H‖ ≤ c * overlap H := by
  obtain ⟨c,hc,hp⟩ := cp_bound M
  refine ⟨c,hc,fun H h => ?_⟩
  induction h with
  | pure P => exact hp P
  | add _ _ i j => rw [overlap_add,mul_add]; exact Bound.add i j

end Transverse
end Hubbard

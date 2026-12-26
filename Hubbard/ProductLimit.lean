module

public import Hubbard.Euler
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

open NormedSpace
namespace ProductLimit
variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]


omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem telescoping {a : ℝ} {x y : A} (ha : 1 ≤ a) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) (n : ℕ) :
    ‖x^n-y^n‖ ≤ n * ‖x-y‖ * a^n := by
  have h0 := zero_le_one.trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y = (x^n-y^n)*x + y^n*(x-y) by noncomm_ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    have hz := (norm_pow_le y n).trans (pow_le_pow_left₀ (norm_nonneg _) hy n)
    have h₁ := mul_le_mul ih hx (norm_nonneg _) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hz (norm_nonneg (x-y))
    refine (add_le_add h₁ h₂).trans ?_
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg (pow_nonneg h0 n) (norm_nonneg (x-y)))]


omit [NormOneClass A] [CompleteSpace A] in
theorem tangent {f : ℝ → A} {x : A} (h : HasDerivAt f x 0) (hf : f 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (n:ℝ)⁻¹ - 1)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_ne_zero (by positivity)
  simpa only [Function.comp_def,zero_add,hf,inv_inv] using h.tendsto_slope_zero.comp ht

omit [CompleteSpace A] in
theorem growth {f : ℝ → A} {x : A} (h : HasDerivAt f x 0) (hf : f 0 = 1) :
    ∀ᶠ n : ℕ in atTop, ‖f (n:ℝ)⁻¹‖ ≤ Real.exp ((‖x‖+1)/n) := by
  filter_upwards [eventually_gt_atTop 0,
    (tangent h hf).norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with n hn hl
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_comm] at hl
  have hh := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr hl.le
  exact (norm_le_norm_sub_add _ (1:A)).trans ((add_le_add hh norm_one.le).trans
    (Real.add_one_le_exp _))

theorem product {f : ℝ → A} {x : A} (h : HasDerivAt f x 0) (hf : f 0 = 1) :
    Tendsto (fun n : ℕ => (f (n:ℝ)⁻¹)^n) atTop (𝓝 (exp x)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let g (t : ℝ) := exp (t • x)
  have hg : HasDerivAt g x 0 := by simpa [g] using hasDerivAt_exp_smul_const x (0:ℝ)
  have hg0 : g 0 = 1 := by simp [g]
  have ht := ((tangent h hf).sub (tangent hg hg0)).norm.mul_const (Real.exp (‖x‖+1))
  simp only [sub_self,norm_zero,zero_mul,← smul_sub,sub_sub_sub_cancel_right] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [growth h hf,growth hg hg0,eventually_gt_atTop 0] with n hn hm hp
  have he : (g (n:ℝ)⁻¹)^n = exp x := by
    rw [show g (n:ℝ)⁻¹ = exp ((n:ℝ)⁻¹ • x) from rfl,← exp_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  have hk := telescoping (Real.one_le_exp (by positivity)) hn hm n
  rw [he,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hk
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact hk

end ProductLimit
end Hubbard

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


open scoped ComplexOrder MatrixOrder
open NormedSpace

theorem contraction_step {A : Op X} (ha : A.PosSemidef) (hn : ‖A‖ ≤ 1) :
    ‖(1:Op X) - A‖ ≤ 1 := by
  have h0 : A ≤ 1 := by
    simpa only [map_one] using (CStarAlgebra.norm_le_iff_le_algebraMap A zero_le_one ha.nonneg).mp hn
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one (sub_nonneg.mpr h0),map_one]
  exact sub_le_self _ ha.nonneg

theorem contraction_exp {A : Op X} (ha : A.PosSemidef) : ‖exp (-A)‖ ≤ 1 := by
  have hd : HasDerivAt (fun r : ℝ => 1 - r • A) (-A) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const A).const_sub 1
  apply le_of_tendsto (ProductLimit.product hd (by simp)).norm
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖A‖),
    eventually_gt_atTop 0] with n hn hp
  apply (norm_pow_le _ _).trans
  apply pow_le_one₀ (norm_nonneg _)
  apply contraction_step (ha.smul (by positivity))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
  exact hn

theorem contraction_time {A : Op X} (ha : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ‖Flow.U (-A) t‖ ≤ 1 := by
  rw [Flow.U,smul_neg]
  exact contraction_exp (ha.smul ht)
end Hubbard.Electron

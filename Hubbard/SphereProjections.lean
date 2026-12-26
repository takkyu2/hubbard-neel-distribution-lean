module

public import Hubbard.UniqueSphere

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem
open XY.Square Mixed Rotations Set Algebra Submodule
variable {p q : ProbabilityMeasure Direction}

theorem projected_bound (a : Vector3) (ha : UnitAxis a) (d : Direction) :
    |Problem.projection a d| ≤ R := by
  obtain ⟨t,u,h⟩ := Mixed.projection ha
  change |linear a d| ≤ R
  rw [h]
  let e := tilt t (quarter (tilt u d))
  change |R * e.val.2| ≤ R
  rw [abs_mul,abs_of_pos radius_pos]
  apply mul_le_of_le_one_right radius_nonneg
  exact abs_le.mpr (by constructor <;> nlinarith [on_sphere e])

theorem IsSphere.polynomial (h : IsSphere p) {a : Vector3} (ha : UnitAxis a)
    (f : Polynomial ℝ) :
    (∫ d, f.eval (Problem.projection a d) ∂(p : Measure Direction)) =
      Weak.expectation R (fun x => f.eval x) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    have hF (g : Polynomial ℝ) :
        Integrable (fun d => g.eval (Problem.projection a d)) (p : Measure Direction) :=
      (g.continuous.comp (linear a).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simp only [Polynomial.eval_add,integral_add (hF f) (hF g),hf,hg,Weak.expectation,
      intervalIntegral.integral_add (f.continuous.intervalIntegrable _ _)
        (g.continuous.intervalIntegrable _ _),add_div]
  | monomial k c =>
    simp only [Polynomial.eval_monomial,integral_const_mul,h a ha k,← Weak.monomial radius_pos,
      Weak.expectation,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem IsSphere.integrate (h : IsSphere p) {a : Vector3} (ha : UnitAxis a)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ d, f (Problem.projection a d) ∂(p : Measure Direction)) = Weak.expectation R f := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε he
  obtain ⟨g,hg⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn _
    (half_pos he)
  have h₀ := Weak.bound radius_pos le_rfl g.continuous hf hg
  have h₁ : |Weak.expectation R (fun x => g.eval x) -
      (∫ d, f (Problem.projection a d) ∂(p : Measure Direction))| ≤ ε/2 := by
    have hm {u : ℝ → ℝ} (hu : Continuous u) :
        Integrable (fun d => u (Problem.projection a d)) (p : Measure Direction) :=
      (hu.comp (linear a).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← h.polynomial ha,← integral_sub (hm g.continuous) (hm hf),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=ε/2) ?_).trans_eq (by simp)
    exact ae_of_all _ fun d => (Real.norm_eq_abs _).trans_le
      (hg _ (abs_le.mp (projected_bound _ ha d))).le
  rw [abs_le] at h₀ h₁ ⊢
  constructor <;> linarith only [h₀,h₁]

/-- The pushforward is the normalized restriction of Lebesgue measure. -/
theorem IsSphere.pushforward (h : IsSphere p) {a : Vector3} (ha : UnitAxis a) :
    p.map (Problem.projection a) = Weak.uniform R radius_pos := by
  have hp : Continuous (Problem.projection a) := (linear a).continuous
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [ProbabilityMeasure.toMeasure_map,integral_map hp.measurable.aemeasurable
    f.continuous.aestronglyMeasurable,Weak.integral_uniform]
  exact h.integrate ha f.continuous

end Hubbard.Problem

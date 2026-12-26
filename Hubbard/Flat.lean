module

public import Hubbard.Weak

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

namespace Weak

def point : ProbabilityMeasure ℝ := ⟨Measure.dirac 0,by infer_instance⟩

/-- Includes the point mass convention at radius zero. -/
def flat (r : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < r then uniform r h else point

theorem flat_pos {r : ℝ} (h : 0 < r) : flat r = uniform r h := dite_eq_left h

variable {Ω : ℕ → Type} {ρ : ∀ n, Law (Ω n)} {v : ∀ n, Ω n → ℝ}

theorem poly_zero (hm : Moments ρ v 0) (p : Polynomial ℝ) :
    Tendsto (fun n => (ρ n).E (fun i => p.eval (v n i))) atTop (𝓝 (p.eval 0)) := by
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    simp only [Polynomial.eval_add,Law.add]
    exact ih.add ik
  | monomial k a =>
    simp only [Polynomial.eval_monomial,Law.mul]
    have ht : unifMoment 0 k = 0^k := by
      cases k <;> simp [unifMoment]
    simpa only [ht] using (hm k).const_mul a

theorem distribution_flat [∀ n, Fintype (Ω n)] {c r : ℝ} (hr : 0 ≤ r) (hc : r ≤ c)
    (hv : ∀ n i, |v n i| ≤ c) (hm : Moments ρ v r) :
    Tendsto (fun n => (ρ n).measure (v n)) atTop (𝓝 (flat r)) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hx : (flat 0 : Measure ℝ) = Measure.dirac 0 := by
      rw [flat,dite_eq_right (lt_irrefl (0:ℝ))]
      rfl
    simp only [hx,integral_dirac,Law.integral_measure]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : 0 < ε/3 := by positivity
    obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-c) c f f.continuous.continuousOn _ he
    have hz := hp 0 ⟨by linarith,hc⟩
    filter_upwards [Metric.tendsto_nhds.mp (poly_zero hm p) _ he] with n hn
    have hi : |(ρ n).E (fun i => p.eval (v n i)) - (ρ n).E (fun i => f (v n i))| ≤ ε/3 := by
      rw [← Law.sub]
      exact (ρ n).abs_bound fun i => (hp _ (abs_le.mp (hv n i))).le
    rw [Real.dist_eq,abs_lt] at hn ⊢
    rw [abs_lt] at hz
    rw [abs_le] at hi
    constructor <;> linarith
  rw [flat_pos h]
  exact distribution h hc hv hm

end Weak
end Hubbard

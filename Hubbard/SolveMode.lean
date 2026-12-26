module

public import Hubbard.TwoSides

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Set
namespace Hubbard.ChargeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b d M C : ℝ} {f g : ℝ → E} {B B' : ℝ → ℝ}


variable [CompleteSpace E]

def solve (d a : ℝ) (v : E) (g : ℝ → E) (t : ℝ) : E :=
  Real.exp (d*t) • (Real.exp (-(d*a)) • v + ∫ s in a..t, Real.exp (-(d*s)) • g s)

omit [CompleteSpace E] in
theorem solve_at (d a : ℝ) (v : E) (g : ℝ → E) : solve d a v g a = v := by
  simp only [solve,intervalIntegral.integral_same,add_zero,smul_smul,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem solve_deriv (d a : ℝ) (v : E) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (solve d a v g) (d • solve d a v g t + g t) t := by
  have hi : Continuous (fun s => Real.exp (-(d*s)) • g s) := by fun_prop
  have he : HasDerivAt (fun s => Real.exp (d*s)) (Real.exp (d*t)*d) t := by
    simpa using ((hasDerivAt_id' t).const_mul d).exp
  have h := intervalIntegral.integral_hasDerivAt_right
    (hi.intervalIntegrable a t) hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt
  convert he.smul (h.const_add (Real.exp (-(d*a)) • v)) using 1
  · rfl
  simp only [solve,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  module

end Hubbard.ChargeFlow

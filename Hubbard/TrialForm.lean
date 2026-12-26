module

public import Hubbard.Unfreeze
public import Hubbard.ReadPure

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

variable {G o} {t u e h K : ℝ} {d f : Space X → ℝ} {v : Ket X}
    {ι : Type} {I : Finset ι} {D : ι → Space X → ℝ}

theorem Form.integrated (hh : Form G o p t u e h K d)
    (hv : Half o v) (cf : Continuous f) :
    |meanTest G o v p f d| ≤ K*(∫ r, mass (ray G o v f r) ∂base X p) +
      (∫ r, drift G o v t u e f r ∂base X p) / (t^2/u) / h := by
  have hi := (drift_cont G o v t u e cf).integrable_of_hasCompactSupport
    (μ:=base X p) (.of_compactSpace _)
  have hm : Integrable (fun r => mass (ray G o v f r)) (base X p) := (continuous_mass.comp (ray_cont G o v cf)).integrable_of_hasCompactSupport
    (μ:=base X p) (.of_compactSpace _)
  have hl := (test_cont G o v p cf d).integrable_of_hasCompactSupport
    (μ:=base X p) (.of_compactSpace _)
  unfold meanTest
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul,← integral_div,← integral_div,
    ← integral_add (hm.const_mul K) ((hi.div_const _).div_const h)]
  exact integral_mono hl.abs ((hm.const_mul K).add ((hi.div_const _).div_const h))
    (fun r => hh _ (ray_half G o v hv f r))

theorem quant_family (G : Lattice X) (o : Ordering X) (p : ProbabilityMeasure Axis)
    (I : Finset ι) (cD : ∀ j, Continuous (D j)) :
    quantize G o p (fun r => (↑(∑ j ∈ I, D j r):ℂ)) =
    ∑ j ∈ I, quantize G o p (fun r => D j r) := by
  have hi (j : ι) := int_symbol G o p (f:=fun r => D j r) (by fun_prop)
  unfold quantize
  simp only [Complex.ofReal_sum,Finset.sum_smul]
  exact integral_finsetSum _ fun j _ => hi j

theorem mean_family (G : Lattice X) (o : Ordering X) (v : Ket X) (p : ProbabilityMeasure Axis)
    (I : Finset ι) (cf : Continuous f) (cD : ∀ j, Continuous (D j)) :
    meanTest G o v p f (fun r => ∑ j ∈ I, D j r) =
      ∑ j ∈ I, meanTest G o v p f (D j) := by
  unfold meanTest
  rw [← integral_finsetSum _ (fun j _ =>
    (test_cont G o v p cf (D j)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [test,quant_family _ _ _ _ cD,ev_sum,Complex.re_sum]

theorem Form.on_family
    (hh : Form G o p t u e h K (fun r => ∑ j ∈ I, D j r))
    (hv : Half o v) (cf : Continuous f) (cD : ∀ j, Continuous (D j)) :
    |∑ j ∈ I, meanTest G o v p f (D j)| ≤ K*(∫ r, mass (ray G o v f r) ∂base X p) +
      (∫ r, drift G o v t u e f r ∂base X p) / (t^2/u) / h := by
  rw [← mean_family G o v p I cf cD]
  exact hh.integrated hv cf

end Readout
end Hubbard.Electron

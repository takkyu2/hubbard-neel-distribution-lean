module

public import Hubbard.AntipodalLaw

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

variable {f : Space X → ℂ}

def tally (f : Space X → ℂ) (r : Space X) := ∑ q, f (record q r) • atom G o r q

@[fun_prop] theorem tally_cont (hf : Continuous f) : Continuous (tally G o f) := by
  unfold tally;fun_prop

theorem tally_integral (h : MeasurePreserving opposite (ref p) (ref p)) (hf : Continuous f) :
    (∫ r, tally G o f r ∂base X p) = quantize G o p f := by
  have hc (q : Config X) : Continuous (fun r => f (record q r) • atom G o r q) := by fun_prop
  have ht (q) : (∫ r, f (record q r) • atom G o r q ∂base X p) =
      ∫ r, f r • atom G o (record q r) q ∂base X p := by
    have hh := integral_map (record_cont q).measurable.aemeasurable
      ((hc q).aestronglyMeasurable (μ:=(base X p).map (record q)))
    rw [(record_preserves h q).map_eq] at hh
    simpa only [record_record] using hh
  unfold tally quantize
  rw [integral_finsetSum _ (fun q _ => (hc q).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  simp_rw [ht]
  rw [← integral_finsetSum]
  · simp_rw [← Finset.smul_sum,sum_record]
  intro q _
  exact (show Continuous (fun r => f r • atom G o (record q r) q) by fun_prop).integrable_of_hasCompactSupport
    (.of_compactSpace _)

variable (v : Ket X) {g : Space X → ℝ}

def empirical (g : Space X → ℝ) (r : Space X) : ℝ :=
  ∑ q, g (record q r) * (binaryFrame G o r).amplitude v q ^ 2

theorem empirical_re (g : Space X → ℝ) (r : Space X) :
    empirical G o v g r = (ev v (tally G o (fun x => g x) r)).re := by
  unfold empirical tally
  simp only [ev_sum,Complex.re_sum,ev_smul,Complex.re_ofReal_mul,IMS.Frame.amplitude_sq,
    IMS.Frame.element,mul_one,IMS.Frame.sq]
  rfl

@[fun_prop] theorem empirical_cont (hg : Continuous g) :
    Continuous (empirical G o v g) := by
  have h := (functional v).continuous_of_finiteDimensional.comp
    (tally_cont G o (f:=fun x => g x) (by fun_prop))
  simp_rw [show empirical G o v g = _ from funext (empirical_re G o v g)]
  exact Complex.continuous_re.comp h

theorem empirical_integral (h : MeasurePreserving opposite (ref p) (ref p))
    (hg : Continuous g) :
    (∫ r, empirical G o v g r ∂base X p) = ∫ r, g r ∂outcomes G o v p := by
  let L := (functional v).toContinuousLinearMap
  have ht := tally_cont G o (f:=fun x => g x) (by fun_prop)
  rw [ex_real G o v p hg,← tally_integral G o h (by fun_prop)]
  change _ = (L (∫ r, tally G o (fun x => g x) r ∂base X p)).re
  rw [← L.integral_comp_comm (ht.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact (integral_congr_ae (ae_of_all _ (empirical_re G o v g))).trans
    (integral_re ((L.continuous.comp ht).integrable_of_hasCompactSupport (.of_compactSpace _)))

end Readout
end Hubbard.Electron

module

public import Hubbard.OutcomeFrame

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

@[fun_prop] theorem continuous_opposite : Continuous opposite := by unfold opposite; fun_prop

@[simp] theorem opposite_twice (d : Axis) : opposite (opposite d) = d := by
  apply Subtype.ext
  simp [opposite]

theorem opposite_tilt (t : ℝ) : Function.Commute opposite (tilt t) := by
  intro d
  apply Subtype.ext
  apply Prod.ext
  · apply Complex.ext <;> simp [opposite,tilt];ring
  simp [opposite,tilt];ring

theorem opposite_quarter : Function.Commute opposite quarter := by
  intro d
  apply Subtype.ext
  simp [opposite,quarter]

def symmetricLaw (p : ProbabilityMeasure Axis) : ProbabilityMeasure Axis :=
  ⟨(2:ENNReal)⁻¹ • (ref p + (ref p).map opposite),⟨by
    rw [smul_apply,add_apply,Measure.map_apply continuous_opposite.measurable
      MeasurableSet.univ,Set.preimage_univ,measure_univ,one_add_one_eq_two,smul_eq_mul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩⟩

theorem symmetric_preserve (p : ProbabilityMeasure Axis) :
    MeasurePreserving opposite (ref (symmetricLaw p)) (ref (symmetricLaw p)) := by
  have hm := continuous_opposite.measurable
  refine ⟨hm,?_⟩
  change Measure.map opposite ((2:ENNReal)⁻¹ • (ref p + (ref p).map opposite)) =
    (2:ENNReal)⁻¹ • (ref p + (ref p).map opposite)
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_add _ _ hm,Measure.map_map hm hm,
    show opposite ∘ opposite = id by funext d;exact opposite_twice d,Measure.map_id,add_comm]

theorem symmetric_map {f : Axis → Axis} (hf : Continuous f)
    (hc : Function.Commute opposite f) (hp : p.map f = p) :
    (symmetricLaw p).map f = symmetricLaw p := by
  apply ProbabilityMeasure.toMeasure_injective
  have hq : Measure.map f (ref p) = ref p := by
    unfold ref
    rw [← ProbabilityMeasure.toMeasure_map,hp]
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map f ((2:ENNReal)⁻¹ • (ref p + (ref p).map opposite)) =
    (2:ENNReal)⁻¹ • (ref p + (ref p).map opposite)
  rw [Measure.map_smul _ hf.measurable.aemeasurable,Measure.map_add _ _ hf.measurable,hq,
    Measure.map_map hf.measurable continuous_opposite.measurable,
    show f ∘ opposite = opposite ∘ f from funext fun d => (hc d).symm,
    ← Measure.map_map continuous_opposite.measurable hf.measurable,hq]

theorem symmetric_uniform (hp : Mixed.Uniform p) : Mixed.Uniform (symmetricLaw p) :=
  ⟨fun t => symmetric_map (continuous_tilt t) (opposite_tilt t) (hp.meridian t),
    symmetric_map continuous_quarter opposite_quarter hp.axial⟩

def chooseAxis (b : Bool) (d : Axis) : Axis := if b then d else opposite d

def record (q : Config X) (r : Space X) : Space X := fun i => chooseAxis (q i) (r i)

@[fun_prop] theorem chooseAxis_cont (b : Bool) : Continuous (chooseAxis b) := by
  cases b
  · exact continuous_opposite
  exact continuous_id

omit [Fintype X] in
@[fun_prop] theorem record_cont (q : Config X) : Continuous (record q) := by
  unfold record;fun_prop

omit [Fintype X] in
@[simp] theorem record_record (q : Config X) (r : Space X) : record q (record q r) = r := by
  funext i
  cases h : q i <;> simp [record,chooseAxis,h]

theorem record_preserves (h : MeasurePreserving opposite (ref p) (ref p)) (q : Config X) :
    MeasurePreserving (record q) (base X p) (base X p) := by
  have H (i : X) : MeasurePreserving (chooseAxis (q i)) (ref p) (ref p) := by
    cases q i
    · exact h
    exact MeasurePreserving.id _
  refine ⟨(record_cont q).measurable,?_⟩
  unfold record base Factor.law
  rw [Measure.pi_map_pi (f:=fun i => chooseAxis (q i))
    (fun i => (H i).measurable.aemeasurable)]
  simp_rw [(H _).map_eq]

theorem sum_record (r : Space X) :
    ∑ q, atom G o (record q r) q = sheet G o r := by
  refine Eq.trans ?_ ((binary (fun i b => axisP G o i (chooseAxis b (r i)) b)).trans ?_)
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold atom stack Factor.sequence record
    rfl
  unfold sheet parts Factor.sequence
  simp only [chooseAxis,ite_true,Bool.false_eq_true,ite_false,axisP_opposite]

end Readout
end Hubbard.Electron

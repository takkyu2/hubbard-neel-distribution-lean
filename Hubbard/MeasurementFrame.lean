module

public import Hubbard.MixtureRead

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}


def cycle (d : Axis) := quarter (tilt (Real.pi/2) d)
def around (φ : ℝ) (d : Axis) := cycle (cycle (tilt φ (cycle d)))
def frame (θ φ : ℝ) (d : Axis) := around φ (tilt (-θ) d)

@[fun_prop] theorem cycle_cont : Continuous cycle :=
  continuous_quarter.comp (continuous_tilt _)

@[fun_prop] theorem around_cont (φ : ℝ) : Continuous (around φ) :=
  cycle_cont.comp (cycle_cont.comp ((continuous_tilt _).comp cycle_cont))

@[fun_prop] theorem frame_cont (θ φ : ℝ) : Continuous (frame θ φ) :=
  (around_cont _).comp (continuous_tilt _)

@[simp] theorem tx' (t : ℝ) (d : Axis) :
    nx (tilt t d) = Real.cos t*nx d - Real.sin t*nz d := rfl
@[simp] theorem ty' (t : ℝ) (d : Axis) : ny (tilt t d) = ny d := rfl
@[simp] theorem tz' (t : ℝ) (d : Axis) :
    nz (tilt t d) = Real.sin t*nx d + Real.cos t*nz d := rfl
@[simp] theorem around_x (φ : ℝ) (d : Axis) :
    nx (around φ d) = Real.cos φ*nx d - Real.sin φ*ny d := by simp [around,cycle];ring
@[simp] theorem around_y (φ : ℝ) (d : Axis) :
    ny (around φ d) = Real.sin φ*nx d + Real.cos φ*ny d := by simp [around,cycle]
@[simp] theorem around_z (φ : ℝ) (d : Axis) : nz (around φ d) = nz d := by simp [around,cycle]

variable (hp : Mixed.Uniform p)
include hp

theorem tilt_preserves (t : ℝ) : MeasurePreserving (tilt t) (ref p) (ref p) := by
  refine ⟨(continuous_tilt t).measurable,?_⟩
  unfold ref
  rw [← ProbabilityMeasure.toMeasure_map,hp.meridian]

theorem cycle_preserves : MeasurePreserving cycle (ref p) (ref p) := by
  have hq : MeasurePreserving quarter (ref p) (ref p) := by
    refine ⟨continuous_quarter.measurable,?_⟩
    unfold ref
    rw [← ProbabilityMeasure.toMeasure_map,hp.axial]
  exact hq.comp (tilt_preserves hp _)

theorem frame_preserves (θ φ : ℝ) : MeasurePreserving (frame θ φ) (ref p) (ref p) :=
  (cycle_preserves hp).comp ((cycle_preserves hp).comp ((tilt_preserves hp φ).comp
    ((cycle_preserves hp).comp (tilt_preserves hp (-θ)))))

variable {X : Type} [Fintype X]

def turnAll (θ φ : ℝ) (r : Space X) : Space X := fun i => frame θ φ (r i)

omit hp [Fintype X] in
@[fun_prop] theorem turnAll_cont (θ φ : ℝ) : Continuous (turnAll (X:=X) θ φ) := by
  unfold turnAll;fun_prop

theorem turnAll_preserves (θ φ : ℝ) :
    MeasurePreserving (turnAll θ φ) (base X p) (base X p) := by
  refine ⟨(turnAll_cont θ φ).measurable,?_⟩
  unfold turnAll base Factor.law
  rw [Measure.pi_map_pi (f:=fun _ : X => frame θ φ) (fun _ => (frame_preserves hp θ φ).measurable.aemeasurable)]
  simp_rw [(frame_preserves hp θ φ).map_eq]

omit hp

variable (G : Lattice X) (o : Ordering X)

theorem frame_spin (θ φ : ℝ) (d : Axis) (i : X) :
    act (rotateSpin o θ φ) (spin o i d) = spin o i (frame θ φ d) := by
  simp only [spin,rotateSpin,act_chain,act_add,act_smul,act_sub,
    Flow.plane (meridian_adj o) (meridian_z o i) (meridian_x o i),
    Flow.reverse (meridian_adj o) (meridian_z o i) (meridian_x o i),
    Flow.stay (meridian_adj o) (meridian_y o i),
    Flow.plane (azimuth_adj o) (azimuth_x o i) (azimuth_y o i),
    Flow.reverse (azimuth_adj o) (azimuth_x o i) (azimuth_y o i),
    Flow.stay (azimuth_adj o) (azimuth_z o i),
    frame,around_x,around_y,around_z,tx',ty',tz',Real.cos_neg,Real.sin_neg]
  push_cast
  module

theorem frame_sheet (θ φ : ℝ) (r : Space X) :
    act (rotateSpin o θ φ) (sheet G o r) = sheet G o (turnAll θ φ r) := by
  unfold sheet parts Factor.sequence
  induction (Finset.univ (α:=X)).toList with
  | nil => exact (rotateSpin_gate o θ φ).one
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,(rotateSpin_gate o θ φ).act_mul,ih,
      List.map_cons,List.prod_cons]
    simp only [localOp,act_add,(rotateSpin_gate o θ φ).one,act_smul,frame_spin,turnAll]

end Readout
end Hubbard.Electron

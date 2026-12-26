module

public import Hubbard.MeasurementFrame

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)

def transport (U : Operator X) : Operator X →ₗ[ℂ] Operator X where
  toFun := act U
  map_add' := act_add U
  map_smul' c A := act_smul U A c

theorem change_axis (hp : Mixed.Uniform p) (θ φ : ℝ) {f g : Space X → ℂ}
    (hf : Continuous f) (h : ∀ r, f (turnAll θ φ r) = g r) :
    quantize G o p f = act (rotateSpin o θ φ) (quantize G o p g) := by
  have ht := turnAll_preserves (X:=X) hp θ φ
  have hg : Continuous g := (hf.comp (turnAll_cont θ φ)).congr h
  let T := (transport (rotateSpin o θ φ)).toContinuousLinearMap
  refine Eq.trans ?_ (T.integral_comp_comm (int_symbol G o p hg))
  have hm := integral_map ht.measurable.aemeasurable
    (μ:=base X p) (hf.smul (sheet_cont G o)).aestronglyMeasurable
  rw [ht.map_eq] at hm
  refine hm.trans (integral_congr_ae (ae_of_all _ fun r => ?_))
  change f (turnAll θ φ r) • sheet G o (turnAll θ φ r) =
    act (rotateSpin o θ φ) (g r • sheet G o r)
  rw [h,act_smul,frame_sheet]

abbrev Vector := ℝ × ℝ × ℝ

def axisValue (a : Vector) (d : Axis) : ℝ := a.1*mx d + a.2.1*my d + a.2.2*mz d

def wedge (a : Vector) (d e : Axis) : ℝ :=
  a.1 * (my d * mz e - mz d * my e) + a.2.1 * (mz d * mx e - mx d * mz e) +
  a.2.2 * (mx d * my e - my d * mx e)

def pole (θ φ : ℝ) : Vector := (Real.sin θ*Real.cos φ,Real.sin θ*Real.sin φ,Real.cos θ)

theorem pole_all {a : Vector} (h : Direction a) : ∃ θ φ, a = pole θ φ := by
  obtain ⟨θ,φ,hx,hy,hz⟩ := h.polar
  exact ⟨θ,φ,by rw [pole,hx,hy,hz]⟩

theorem current_axis (θ φ : ℝ) (d : Axis) :
    axisValue (pole θ φ) (frame θ φ d) = mz d := by
  simp only [axisValue,pole,mx,my,mz,frame,around_x,around_y,around_z,
    tx',ty',tz',Real.cos_neg,Real.sin_neg]
  linear_combination
    (3/2*Real.sin θ*(Real.cos θ*nx d + Real.sin θ*nz d)) * Real.cos_sq_add_sin_sq φ +
    (3/2*nz d) * Real.cos_sq_add_sin_sq θ

theorem current_plane (θ φ : ℝ) (d e : Axis) :
    wedge (pole θ φ) (around φ d) (around φ e) =
    wedge (Real.sin θ,0,Real.cos θ) d e := by
  have hx (v : Axis) : mx (around φ v) = Real.cos φ*mx v - Real.sin φ*my v := by
    rw [mx,around_x,mx,my];ring
  have hy (v : Axis) : my (around φ v) = Real.sin φ*mx v + Real.cos φ*my v := by
    rw [my,around_y,mx,my];ring
  have hz (v : Axis) : mz (around φ v) = mz v := by rw [mz,around_z,mz]
  simp only [wedge,pole,hx,hy,hz]
  linear_combination (Real.sin θ*(my d*mz e - mz d*my e) +
    Real.cos θ*(mx d*my e - my d*mx e))*Real.cos_sq_add_sin_sq φ

theorem current_cross (θ φ : ℝ) (d e : Axis) :
    wedge (pole θ φ) (frame θ φ d) (frame θ φ e) = mx d*my e - my d*mx e := by
  rw [frame,frame,current_plane]
  simp only [wedge,mx,my,mz,tx',ty',tz',Real.cos_neg,Real.sin_neg]
  linear_combination (9/4*(nx d*ny e - ny d*nx e))*Real.cos_sq_add_sin_sq θ

end Readout
end Hubbard.Electron

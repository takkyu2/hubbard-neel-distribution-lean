module

public import Hubbard.SiteRead

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}
abbrev ref (p : ProbabilityMeasure Axis) := (p : Measure Axis)



theorem remains {g : Axis → Axis} (hg : Continuous g) (he : p.map g = p)
    {f : Axis → ℂ} (hf : Continuous f) :
    (∫ d, f (g d) ∂ref p) = ∫ d, f d ∂ref p := by
  unfold ref
  rw [← integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable,
    ← ProbabilityMeasure.toMeasure_map,he]

@[simp] theorem qx (d : Axis) : nx (quarter d) = -ny d := by
  simp [quarter,nx,ny,Complex.mul_re]

@[simp] theorem qy (d : Axis) : ny (quarter d) = nx d := by
  simp [quarter,nx,ny,Complex.mul_im]

@[simp] theorem qz (d : Axis) : nz (quarter d) = nz d := rfl

@[simp] theorem tx (d : Axis) : nx (tilt Real.pi d) = -nx d := by simp [tilt,nx]
@[simp] theorem ty (d : Axis) : ny (tilt Real.pi d) = ny d := rfl
@[simp] theorem tz (d : Axis) : nz (tilt Real.pi d) = -nz d := by simp [tilt,nz]

theorem xz (d : Axis) : nz (tilt (Real.pi/2) d) = nx d := by simp [tilt,nz,nx]

theorem xyz (hp : Mixed.Uniform p) :
    (∫ d, nx d ^ 2 ∂ref p) = 1/3 ∧
    (∫ d, ny d ^ 2 ∂ref p) = 1/3 ∧
    (∫ d, nz d ^ 2 ∂ref p) = 1/3 := by
  have hx := unchanged (f:=fun d => nx d^2) continuous_quarter hp.axial (cont_x.pow 2)
  have hz := unchanged (f:=fun d => nz d^2) (continuous_tilt (Real.pi/2)) (hp.meridian _) (cont_z.pow 2)
  simp only [qx,neg_sq] at hx
  simp only [xz] at hz
  have hu : ∫ d, (nx d ^ 2 + ny d ^ 2 + nz d ^ 2) ∂ref p = 1 := by simp [unit]
  have hi (f : Axis → ℝ) (hf : Continuous f) : Integrable f (ref p) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop))] at hu
  unfold ref at *
  exact ⟨by linarith,by linarith,by linarith⟩



def wave (q : ℝ) (d : Axis) : ℂ := Complex.exp ((q*nz d:ℝ) * Complex.I)
@[fun_prop] theorem cont_wave (q : ℝ) : Continuous (wave q) := by unfold wave;fun_prop

@[simp] theorem wave_quarter (q : ℝ) (d : Axis) : wave q (quarter d) = wave q d := rfl

@[simp] theorem wave_reverse (q : ℝ) (d : Axis) :
    wave q (tilt Real.pi d) = conj (wave q d) := by
  rw [wave,wave,tz,← Complex.exp_conj]
  simp

theorem quarter_zero (hp : Mixed.Uniform p) {f : Axis → ℂ} (hf : Continuous f)
    (h : ∀ d, f (quarter (quarter d)) = -f d) :
    ∫ d, f d ∂ref p = 0 := by
  have hh := remains continuous_quarter hp.axial (f:=fun d => f (quarter d))
    (hf.comp continuous_quarter)
  simp only [h,integral_neg,remains continuous_quarter hp.axial hf] at hh
  exact neg_eq_self.mp hh



theorem quarter_cross (hp : Mixed.Uniform p) (q : ℝ) :
    ∫ d, wave q d*(nx d:ℂ)*ny d ∂ref p = 0 := by
  have hh := remains continuous_quarter hp.axial
    (f:=fun d => wave q d*(nx d:ℂ)*ny d) (by fun_prop)
  have hu (d : Axis) : wave q (quarter d)*(nx (quarter d):ℂ)*ny (quarter d) =
      -(wave q d*(nx d:ℂ)*ny d) := by simp; ring
  simp only [hu,integral_neg] at hh
  exact neg_eq_self.mp hh

theorem quarter_square (hp : Mixed.Uniform p) (q : ℝ) :
    (∫ d, wave q d*(ny d:ℂ)^(2:ℕ) ∂ref p) = ∫ d, wave q d*(nx d:ℂ)^(2:ℕ) ∂ref p := by
  refine Eq.trans ?_ (remains continuous_quarter hp.axial
    (f:=fun d => wave q d*(nx d:ℂ)^(2:ℕ)) (by fun_prop))
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  dsimp only
  rw [wave_quarter,qx,Complex.ofReal_neg,neg_sq]

theorem real_of (hp : Mixed.Uniform p) {f : Axis → ℂ} (hf : Continuous f)
    (h : ∀ d, f (tilt Real.pi d) = conj (f d)) :
    ((∫ d, f d ∂ref p).re:ℂ) = ∫ d, f d ∂ref p := by
  have hh := remains (continuous_tilt _) (hp.meridian Real.pi) hf
  simp only [h,integral_conj] at hh
  exact Complex.conj_eq_iff_re.mp hh

theorem imag_of (hp : Mixed.Uniform p) {f : Axis → ℂ} (hf : Continuous f)
    (h : ∀ d, f (tilt Real.pi d) = -conj (f d)) :
    Complex.I * ((∫ d, f d ∂ref p).im:ℂ) = ∫ d, f d ∂ref p := by
  have hh := remains (continuous_tilt _) (hp.meridian Real.pi) hf
  simp only [h,integral_neg,integral_conj] at hh
  apply Complex.ext <;> simp
  have he := congrArg Complex.re hh
  simp at he
  linarith


end Readout
end Hubbard.Electron

module

public import Hubbard.SymmetricRead

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

def avg (p : ProbabilityMeasure Axis) (q : ℝ) :=
  (∫ d, wave q d ∂ref p).re

def odd (p : ProbabilityMeasure Axis) (q : ℝ) :=
  (∫ d, wave q d*(nz d:ℂ) ∂ref p).im

def trans (p : ProbabilityMeasure Axis) (q : ℝ) :=
  (∫ d, wave q d*(nx d:ℂ)^(2:ℕ) ∂ref p).re

theorem avg_complex (hp : Mixed.Uniform p) (q : ℝ) :
    (avg p q:ℂ) = ∫ d, wave q d ∂ref p :=
  real_of hp (cont_wave _) (wave_reverse q)

theorem odd_complex (hp : Mixed.Uniform p) (q : ℝ) :
    Complex.I * (odd p q:ℂ) = ∫ d, wave q d*(nz d:ℂ) ∂ref p :=
  imag_of hp (by fun_prop) (by intro d; simp)

theorem trans_complex (hp : Mixed.Uniform p) (q : ℝ) :
    (trans p q:ℂ) = ∫ d, wave q d*(nx d:ℂ)^(2:ℕ) ∂ref p :=
  real_of hp (by fun_prop) (by intro d; simp)



@[simp] theorem wave_norm (q : ℝ) (d : Axis) : ‖wave q d‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem abs_avg (q : ℝ) : |avg p q| ≤ 1 := by
  have he : ∀ d, ‖wave q d‖ ≤ 1 := by intro d; simp
  exact (Complex.abs_re_le_norm _).trans (by
    simpa using norm_integral_le_of_norm_le_const (μ:=ref p) (ae_of_all _ he))

theorem abs_trans (hp : Mixed.Uniform p) (q : ℝ) : |trans p q| ≤ 1/3 := by
  rw [← (xyz hp).1]
  refine (Complex.abs_re_le_norm _).trans (norm_integral_le_of_norm_le ?_ ?_)
  · exact (cont_x.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact ae_of_all _ fun d => by simp

theorem abs_odd (hp : Mixed.Uniform p) (q : ℝ) : |odd p q| ≤ |q|/3 := by
  have hi : Integrable (fun d => wave q d * (nz d:ℂ)) (ref p) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have he : odd p q = ∫ d, Real.sin (q*nz d) * nz d ∂ref p := by
    have hh : (∫ d, (wave q d*(nz d:ℂ)).im ∂ref p) = odd p q := integral_im hi
    rw [← hh]
    simp only [wave,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
      Complex.exp_ofReal_mul_I_im]
  have hu : |q|/3 = ∫ d, |q| *(nz d)^2 ∂ref p := by
    rw [integral_const_mul,(xyz hp).2.2];ring
  rw [he,hu,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)) ?_
  refine ae_of_all _ (fun d => ?_)
  rw [Real.norm_eq_abs,abs_mul,← sq_abs (nz d),sq,← mul_assoc,← abs_mul q (nz d)]
  exact mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg _)



@[simp] theorem wave_zero (d : Axis) : wave 0 d = 1 := by simp [wave]

@[simp] theorem avg_zero : avg p 0 = 1 := by simp [avg]

theorem odd_zero (hp : Mixed.Uniform p) : odd p 0 = 0 := by
  simpa using abs_odd hp 0

theorem trans_zero (hp : Mixed.Uniform p) : trans p 0 = 1/3 := by
  have hx : (∫ d, (nx d:ℂ)^(2:ℕ) ∂ref p) = (1:ℂ)/3 := by
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal,(xyz hp).1];norm_num
  simp only [trans,wave_zero,one_mul,hx]
  norm_num


end Readout
end Hubbard.Electron

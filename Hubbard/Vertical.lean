module

public import Hubbard.Emitter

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


open Record.Signal
variable (hp : Mixed.Uniform p)
include hp


theorem z_zero :
    (∫ d, (nz d:ℂ) ∂ref p) = 0 := by
  simpa [odd_zero hp] using (odd_complex hp 0).symm

theorem z_two :
    (∫ d, (nz d:ℂ) * nz d ∂ref p) = (1:ℂ)/3 := by
  simp_rw [← Complex.ofReal_mul,← sq]
  rw [integral_complex_ofReal,(xyz hp).2.2];norm_num

theorem z_three :
    (∫ d, (nz d:ℂ)*nz d*nz d ∂ref p) = 0 := by
  have h := remains (continuous_tilt _) (hp.meridian Real.pi)
    (f:=fun d => (nz d:ℂ)*nz d*nz d) (by fun_prop)
  simp only [tz,Complex.ofReal_neg,neg_mul,mul_neg,neg_neg,integral_neg] at h
  exact neg_eq_self.mp h



def mz (d : Axis) : ℝ := 3/2 * nz d

omit hp in
@[fun_prop] theorem cont_mz : Continuous mz := by unfold mz;fun_prop

theorem orient_z (i : X) : read G o p i (fun d => (mz d:ℂ)) =
    (G.sign i:ℂ) • sz o i := by
  have hx : (∫ d, (nz d:ℂ)*nx d ∂ref p) = 0 :=
    quarter_zero hp (by fun_prop) (by intro d; simp)
  have hy : (∫ d, (nz d:ℂ)*ny d ∂ref p) = 0 :=
    quarter_zero hp (by fun_prop) (by intro d; simp)
  rw [formula G o i _ (by fun_prop)]
  simp only [mz,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    mul_assoc (3/2:ℂ),integral_const_mul,z_zero hp,hx,hy,z_two hp,mul_zero,zero_smul,
    zero_add,smul_smul]
  congr 1
  ring

theorem orient_z_sq (i : X) : read G o p i (fun d => ((mz d ^ 2:ℝ):ℂ)) =
    (3/4:ℂ) • (1:Operator X) := by
  have hx : (∫ d, (nz d:ℂ)*nz d*nx d ∂ref p) = 0 :=
    quarter_zero hp (by fun_prop) (by intro d; simp)
  have hy : (∫ d, (nz d:ℂ)*nz d*ny d ∂ref p) = 0 :=
    quarter_zero hp (by fun_prop) (by intro d; simp)
  rw [formula G o i _ (by fun_prop)]
  have he (d : Axis) : ((mz d ^ 2:ℝ):ℂ) = (9/4:ℂ)*((nz d:ℂ)*nz d) := by
    unfold mz;push_cast;ring
  simp only [he,mul_assoc (9/4:ℂ),integral_const_mul,z_two hp,hx,hy,z_three hp,
    mul_zero,zero_smul,smul_zero,add_zero]
  congr 1
  ring


end Readout
end Hubbard.Electron

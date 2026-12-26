module

public import Hubbard.Tally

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

variable (v : Ket X) {g : Space X → ℝ}

def ray (g : Space X → ℝ) (r : Space X) : Ket X :=
  (binaryFrame G o r).wave v (fun q => g (record q r))

@[fun_prop] theorem ray_cont (hg : Continuous g) : Continuous (ray G o v g) :=
  (tally_cont G o (f:=fun x => g x) (by fun_prop)).matrix_mulVec continuous_const

theorem ray_half (h : Half o v) (g : Space X → ℝ) (r : Space X) :
    Half o (ray G o v g r) :=
  (binaryFrame G o r).half v _ h

theorem ray_mass (g : Space X → ℝ) (r : Space X) :
    mass (ray G o v g r) = empirical G o v (fun x => (g x)^2) r :=
  (binaryFrame G o r).mass_wave v _

theorem ray_integral (h : MeasurePreserving opposite (ref p) (ref p)) (hg : Continuous g) :
    (∫ r, mass (ray G o v g r) ∂base X p) = ∫ r, g r ^ 2 ∂outcomes G o v p := by
  simp_rw [ray_mass]
  exact empirical_integral G o v h (by fun_prop)

def drift (t u e : ℝ) (g : Space X → ℝ) (r : Space X) : ℝ :=
  energy G o t u (ray G o v g r) - e * mass (ray G o v g r)

@[fun_prop] theorem drift_cont (t u e : ℝ) (hg : Continuous g) : Continuous (drift G o v t u e g) :=
  (Complex.continuous_re.comp ((continuous_ev _).comp (ray_cont G o v hg))).sub
    (continuous_const.mul (continuous_mass.comp (ray_cont G o v hg)))

end Readout
end Hubbard.Electron

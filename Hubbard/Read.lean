module

public import Hubbard.PhaseAverage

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

def read (p : ProbabilityMeasure Axis) (i : X) (f : Axis → ℂ) :=
  ∫ d, f d • localOp G o i d ∂ref p

theorem formula (i : X) (f : Axis → ℂ) (hf : Continuous f) :
    read G o p i f =
      (∫ d, f d ∂ref p) • 1 +
        (2*(G.sign i:ℂ)) • ((∫ d, f d*nx d ∂ref p) • sx o i +
        (∫ d, f d*ny d ∂ref p) • sy o i + (∫ d, f d*nz d ∂ref p) • sz o i) := by
  have hi {g : Axis → Operator X} (hg : Continuous g) : Integrable g (ref p) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs (d : Axis) : f d • localOp G o i d = f d • (1 : Operator X) +
      (2*(G.sign i:ℂ)) • ((f d*nx d) • sx o i + (f d*ny d) • sy o i +
        (f d*nz d) • sz o i) := by
    rw [localOp,smul_add,smul_comm (f d)]
    simp only [spin,smul_add,smul_smul]
  simp only [read,hs]
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)),integral_smul_const,integral_smul,
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),integral_smul_const,integral_smul_const,
    integral_smul_const]


end Readout
end Hubbard.Electron

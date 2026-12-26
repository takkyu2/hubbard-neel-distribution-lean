module

public import Hubbard.FullSignal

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

open Canonical

variable {u₀ α δ : ℝ}

theorem current_estimate (hp : Mixed.Uniform p) (hu₀ : 2 ≤ u₀) (hα : 0 ≤ α) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Band l M b A (t/u) h x u₀ α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ {f}, Averaged he m l M b A x f →
      ∀ {ρ : Operator (Site L)}, MatrixState (spinOrder _) ρ →
        h * |value ρ (quantize (squareBox he) (spinOrder _) p f)| ≤
          (m*h^2*Real.exp (71*δ*x))*ρ.trace.re +
          latency x (t/u)/u * (value ρ (Electron.H (squareBox he) (spinOrder _) t u)
            - energy (squareBox he) (spinOrder _) t u ψ * ρ.trace.re) := by
  filter_upwards [full_form 0 hu₀ hα ha hd hd'] with x hx
  intro L l M b m A t u h he hu w ψ hg f hf
  exact hx he hu w hg _ (hf.mem hp)


end Readout
end Hubbard.Electron

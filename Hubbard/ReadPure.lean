module

public import Hubbard.SignedRead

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

open Canonical

def pureElectron (v : Ket X) : Operator X := Matrix.vecMulVec v (star v)

theorem pure_half {v : Ket X} (hv : Half o v) : MatrixState o (pureElectron v) :=
  ⟨Matrix.posSemidef_vecMulVec_self_star v,by
    rw [pureElectron,Matrix.mul_vecMulVec,hv,Matrix.smul_vecMulVec]⟩

theorem pure_ev (v : Ket X) (Q : Operator X) : value (pureElectron v) Q = (ev v Q).re := by
  rw [value,pureElectron,Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,
    dotProduct_comm]
  rfl

theorem pure_mass (v : Ket X) : (pureElectron v).trace.re = mass v := by
  simpa only [value,mul_one,ev_one,Complex.ofReal_re] using pure_ev v 1

theorem pure_shift (t u e : ℝ) (v : Ket X) :
    excess G o t u e (pureElectron v) =
    (energy G o t u v - e * mass v) / (t^2/u) := by
  rw [excess,offset_trace,pure_ev,pure_mass]
  rfl

/-- A signed estimate in exchange units. The trial may be unnormalised. -/
def Form (p : ProbabilityMeasure Axis) (t u e h K : ℝ) (d : Space X → ℝ) : Prop :=
  ∀ w : Ket X, Half o w →
    |(ev w (quantize G o p (fun r => d r))).re| ≤ K*mass w +
      (energy G o t u w - e * mass w) / (t^2/u) / h

theorem signed_trial {u₀ α δ : ℝ} (hp : Mixed.Uniform p) (hu₀ : 2 ≤ u₀) (hα : 0 ≤ α)
    (ha : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Band l M b A (t/u) h x u₀ α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ {d : Space (Site L) → ℝ}, Averaged he m l M b A x (fun r => d r) →
      Form (squareBox he) (spinOrder _) p t u (energy (squareBox he) (spinOrder _) t u ψ)
        h (m*h*Real.exp (71*δ*x)) d := by
  filter_upwards [signed_estimate hp hu₀ hα ha hd hd'] with x hx
  intro L l M b m A t u h he hu hb ψ hg d hd w hw
  have ht := hx he hu hb hg hd (pure_half _ hw)
  rwa [pure_ev,pure_mass,pure_shift] at ht

end Readout
end Hubbard.Electron

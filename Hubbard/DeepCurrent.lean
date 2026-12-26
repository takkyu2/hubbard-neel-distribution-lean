module

public import Hubbard.DeepWindow

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Electron.Charge

open Real
variable {a b u v x y z : ℝ} {m q : ℕ}

open XY ChargeFlow Exchange Support
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)} {ρ β c R t : ℝ} {n : ℕ}

open Fermion
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ : Operator (Site L) →L[ℝ] E} {ω : Ordering (Site L)} {e : ℝ}
    {U V : Operator (Site L)} {i j : Site L}

namespace Deep
variable {p α δ ε : ℝ}




/-- One isolated time interval, with all numerical and circuit prices
discharged.  The record-bound input is the supremum over marked products.
The exponent δ is arbitrary and the threshold is uniform in ρ and volume. -/
theorem current_eventually (hp : 2 ≤ p) (ha : 0 ≤ α) (hu : α < 1) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ {L : ℕ} {he : Even (L+3)} {Y : Finset (Site L)}
      {ω : Ordering (Site L)} {ρ c ε : ℝ} {ψ : Ket (Site L)}
      {Ψ : Operator (Site L) →L[ℝ] E} {i j : Site L} {n : ℕ} {U V : Operator (Site L)},
    (log x)^3 ≤ ρ → (Y.card:ℝ) ≤ x^p → 0 ≤ c → exp (-(2*x)) ≤ ε →
    Ground (squareBox he) ω (exp (-ρ)) 1 ψ →
    (∀ A, ‖Ψ A‖ ≤ ‖A‖) →
    Current.Walk (squareBox he) ↑Y i j n → (n:ℝ) ≤ x^α →
    Mask.Product Y U → Mask.Product Y V →
    let q := cutoff x
    let τ := schedule q (slope p x) ρ
    let H := K he ω (exp (-ρ)) (energy (squareBox he) ω (exp (-ρ)) 1 ψ)
    8*τ.span * exp (-ρ)^2 ≤ exp (-(log x)^2) ∧
    (RecordBound ω (Halo.grow Y q) H τ.span c Ψ →
      ‖Ψ (surround H (τ.before (3*q)) (τ.after (3*q)) (U * Current.twist ω i j * V))‖ ≤
        exp (δ*x)*(c+ε)) := by
  filter_upwards [eventually_window hp ha hu hd] with x hx
  intro L he Y ω ρ c ε ψ Ψ i j n U V hr hs hc heps hg hf hw hn hU hV
  obtain ⟨h,_,hl,hf'⟩ := hx hr hs hc heps
  refine ⟨h.scaled_span.trans (exp_le_exp.mpr (neg_le_neg hl)),fun hh => ?_⟩
  have hp' := h.current (at_bottom hg) hf hh hw hU hV
  rw [← mul_assoc] at hp'
  exact hp'.trans (mul_le_mul_of_nonneg_right (hf' n hn) (add_nonneg hc ((exp_pos _).le.trans heps)))


end Deep
end Hubbard.Electron.Charge

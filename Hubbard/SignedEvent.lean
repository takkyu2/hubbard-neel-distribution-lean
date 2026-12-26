module

public import Hubbard.RecoveredTests
public import Hubbard.ElectronicStages

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}

open Fermion Cascade

/-- Signed event estimate for actual electron measurements, given deterministic masks,
the lower-scale bounds, and the residual error estimates. -/
theorem signed_event {μ : ProbabilityMeasure Axis} {δ : ℝ} (hp : Mixed.Uniform μ)
    (hm : MeasurePreserving opposite (ref μ) (ref μ))
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L n B : ℕ} {t u : ℝ} (he : Even (L+3)),
    Large n → logSize n x → 1 ≤ δ*n → side n ≤ L+3 → B ≤ n →
    0 < u → 0 < t/u → t/u ≤ 1 →
    ∀ {φ : Ket (Site L)}, Electron.Ground (squareBox he) (spinOrder _) t u φ →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {E : ι → Edge n L}
      {F : ι → Space (Site L) → ℝ} {p : Plane} {c : ℝ}
      {S : Finset (Site L)} {Y : κ → Finset (Site L)} {a : κ → ℝ}
      {W b J H₀ k d : ℝ} {T : Finset κ} {w q p₀ : κ → ℝ}
      {score : κ → Space (Site L) → ℝ} {U : Finset ι} {M : κ → Finset ι}
      {f g : Space (Site L) → ℝ} {A : Set (Space (Site L))} {Z : κ → Set (Space (Site L))},
      let m := outcomes (squareBox he) (spinOrder _) φ μ
      Multiplicity E B → Tested he n F E p x c →
      Controls (squareBox he) (fun i => (E i).sites) F S Y a (tilt x f (coarse T score))
        (logits x score) W b J H₀ (major n) →
      Sizes k x (exp (71*δ*x)) (major n) W b J H₀ U M q S Y a →
      Decisions m x k T w score Z → Recovery m x k d T w score U M F f p₀ g →
      k * powR x (-1/10000) ≤ d → Continuous f → (∀ r, f r ≤ k * powR x (1/10000)) →
      MeasurableSet A → (∀ r ∈ A, coarse T score r = 0) → (∀ r ∈ A, d ≤ f r) →
      m.real A ≤ exp (-(k * powR x (8001/10000))) := by
  filter_upwards [electronicStages hp hm hd hd'] with x hv
  intro L n B t u he hn hx hδ hL hb hu ht ht' φ hg ι κ _ _ _ _ E F p c S Y a W b J H₀
    k d T w q p₀ score U M f g A Z m hE hF hc hs hh hr hd₁ hf hf₁ hA ha h₁
  let : IsProbabilityMeasure m := prob_outcomes (squareBox he) (spinOrder _) φ hp hg.1
  exact hr.tail hh hs hd₁ hf hf₁
    (hv he hn hx hδ hL hb hu ht ht' hg hE hF hc) hA ha h₁

end Hubbard.Weave

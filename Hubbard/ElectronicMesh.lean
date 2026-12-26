module

public import Hubbard.TestedFamily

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

open Fermion

/-- Uniformly in the choice of score, flags and selection. -/
theorem electronic {μ : ProbabilityMeasure Axis} {δ : ℝ} (hp : Mixed.Uniform μ)
    (hm : MeasurePreserving opposite (ref μ) (ref μ))
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L n B : ℕ} {t u h : ℝ} (he : Even (L+3)),
    Large n → logSize n x → 1 ≤ δ*n → side n ≤ L+3 → B ≤ n →
    0 < u → 0 < t/u → t/u ≤ 1 → exp (-(2*x)) ≤ h → h ≤ exp (-(x/25)) →
    ∀ {φ : Ket (Site L)}, Electron.Ground (squareBox he) (spinOrder _) t u φ →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {E : ι → Edge n L}
      {F : ι → Space (Site L) → ℝ} {p : Plane} {c : ℝ}
      {S : Finset (Site L)} {Y : κ → Finset (Site L)} {a : κ → ℝ}
      {s : Space (Site L) → ℝ} {l : κ → Space (Site L) → ℝ} {W b J H₀ : ℝ},
      Multiplicity E B → Tested he n F E p x c →
      Controls (squareBox he) (fun i => (E i).sites) F S Y a s l W b J H₀ (major n) →
      ∀ I : Config κ → Finset ι,
      let ν := Bias.law (outcomes (squareBox he) (spinOrder _) φ μ) s
      |∫ w, tests l I F w ∂ν| ≤ stageCost (exp (71*δ*x)) (major n) h W
        (∫ w, Readout.area l I w ∂ν) (∫ w, expense S b J H₀ Y a l w ∂ν) := by
  filter_upwards [tilted_estimate (u₀:=4) (α:=99/100) hp hm (by norm_num)
    (by norm_num) (by norm_num) hd hd'] with x hv
  intro L n B t u h he hn hx hδ hL hb hu ht ht' hl hh φ hg ι κ _ _ E F p c S Y a s l W b J H₀
    hE hF hc I
  obtain ⟨N,hN,hf⟩ := hF
  exact hv he hu (hx.portfolio hn hd hδ hb ht ht' hl hh) hg hc I
    (fun σ => edge_sum hE hL hN hf (I σ))

end Hubbard.Weave

module

public import Hubbard.ControlStages
public import Hubbard.ElectronicMesh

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

/-- Joint control for every prefix and every choice of the trial parameter. -/
theorem electronicStages {μ : ProbabilityMeasure Axis} {δ : ℝ} (hp : Mixed.Uniform μ)
    (hm : MeasurePreserving opposite (ref μ) (ref μ))
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L n B : ℕ} {t u : ℝ} (he : Even (L+3)),
    Large n → logSize n x → 1 ≤ δ*n → side n ≤ L+3 → B ≤ n →
    0 < u → 0 < t/u → t/u ≤ 1 →
    ∀ {φ : Ket (Site L)}, Electron.Ground (squareBox he) (spinOrder _) t u φ →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {E : ι → Edge n L}
      {F : ι → Space (Site L) → ℝ} {p : Plane} {c : ℝ}
      {S : Finset (Site L)} {Y : κ → Finset (Site L)} {a : κ → ℝ}
      {s : Space (Site L) → ℝ} {l : κ → Space (Site L) → ℝ} {W b J H₀ : ℝ},
      Multiplicity E B → Tested he n F E p x c →
      Controls (squareBox he) (fun i => (E i).sites) F S Y a s l W b J H₀ (major n) →
      let ν := Bias.law (outcomes (squareBox he) (spinOrder _) φ μ) s
      Stages ν l F x (exp (71*δ*x)) (major n) W (Readout.charge ν S b J H₀ Y a l) := by
  filter_upwards [electronic hp hm hd hd'] with x hv
  intro L n B t u he hn hx hδ hL hb hu ht ht' φ hg ι κ _ _ E F p c S Y a s l W b J H₀
    hE hF hc ν
  let := prob_outcomes (squareBox he) (spinOrder _) φ hp hg.1
  let : IsProbabilityMeasure ν := Bias.prob _ hc.cs
  refine ⟨hc.cl,hc.symbol.cont,?_⟩
  intro A h hh I N hN
  have hz := hv he hn hx hδ hL hb hu ht ht' hh.1 hh.2 hg hE hF (hc.restrict A) I
  refine hz.trans (stageCost_mono (exp_pos _).le (exp_pos _).le hh.pos W hN ?_)
  exact (expense_mean (ν:=ν) hc.cl A).le

end Hubbard.Weave

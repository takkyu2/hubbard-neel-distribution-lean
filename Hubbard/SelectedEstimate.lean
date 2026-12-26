module

public import Hubbard.ReadStep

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

structure Controls {ι κ : Type} [Fintype ι] [Fintype κ] (G : Lattice X)
    (Z : κ → Finset X) (D : κ → Space X → ℝ)
    (S : Finset X) (Y : ι → Finset X) (a : ι → ℝ) (s : Space X → ℝ) (l : ι → Space X → ℝ)
    (W b B H C : ℝ) : Prop where
  overlap : Overlap Z W
  slope : Slope G S s b
  pos : 0 ≤ b
  le_one : b ≤ 1
  score : W*b ≤ 1
  cost : Cost G Y a l B H
  logits : ∀ j, W*|H*a j| ≤ 1
  cs : Continuous s
  cl : ∀ j, Continuous (l j)
  symbol : Supported Z D C

theorem selected_estimate {u₀ α δ : ℝ} (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p))
    (hu₀ : 2 ≤ u₀) (hα : 0 ≤ α) (ha : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L H M m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Canonical.Band H M m A (t/u) h x u₀ α δ →
      ∀ {φ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u φ →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {Z : κ → Finset (Site L)}
        {D : κ → Space (Site L) → ℝ} {S : Finset (Site L)} {Y : ι → Finset (Site L)}
        {a : ι → ℝ} {s : Space (Site L) → ℝ} {l : ι → Space (Site L) → ℝ}
        {W b B H₀ C : ℝ}, Controls (squareBox he) Z D S Y a s l W b B H₀ C →
        ∀ I : Config ι → Finset κ,
        (∀ σ, Averaged he (I σ).card H M m A x (fun r => (↑(∑ z ∈ I σ, D z r):ℂ))) →
        let μ := outcomes (squareBox he) (spinOrder _) φ p
        |recorded μ s l I D| ≤ stageCost (Real.exp (71*δ*x)) C h W
          (footprint μ s l I) (billTotal μ S b B H₀ Y a s l) := by
  filter_upwards [signed_trial hp hu₀ hα ha hd hd'] with x hx
  intro L H M m A t u h he hu hb φ hg ι κ _ _ Z D S Y a s l W b B H₀ C hc I hI
  exact read_step hp hm ((div_pos_iff_of_pos_right hu).mp hb.ratio) hu hg
    ((Real.exp_pos _).trans_le hb.lo) hc.overlap hc.slope hc.pos hc.le_one hc.score
    hc.cost hc.logits hc.cs hc.cl hc.symbol (fun σ => hx he hu hb hg (hI σ))

end Readout
end Hubbard.Electron

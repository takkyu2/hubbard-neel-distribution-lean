module

public import Hubbard.DecisionLaw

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

open IMS IMS.Frame
variable {ι : Type} [Fintype ι] {l : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H₀ b : ℝ} {S : Finset X}

variable {κ : Type} [Fintype κ] {Z : κ → Finset X} {W : ℝ}

variable {F P : Config ι → Space X → ℝ} {I : Config ι → Finset κ}
    {D : κ → Space X → ℝ}

variable (μ : Measure (Space X)) [IsProbabilityMeasure μ]

omit [Fintype κ] in
theorem normalize_step {K C h : ℝ} (cs : Continuous s) (cl : ∀ j, Continuous (l j))
    (cD : ∀ z, Continuous (D z))
    (ht : |recorded μ s l I D| ≤ stageCost K C h W (footprint μ s l I)
      (billTotal μ S b B H₀ Y a s l)) :
    |∫ r, tests l I D r ∂Bias.law μ s| ≤ stageCost K C h W
      (∫ r, area l I r ∂Bias.law μ s)
      (∫ r, expense S b B H₀ Y a l r ∂Bias.law μ s) := by
  have hp := Bias.positive μ cs
  rw [recorded_eq μ cs cl I cD,footprint_eq μ cs cl,billTotal_eq μ cs,abs_mul,abs_of_pos hp] at ht
  apply le_of_mul_le_mul_left _ hp
  exact ht.trans_eq (by unfold stageCost;ring)

theorem tilted_estimate {u₀ α δ : ℝ} (hp : Mixed.Uniform p)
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
        let ν := Bias.law μ s
        |∫ r, tests l I D r ∂ν| ≤ stageCost (Real.exp (71*δ*x)) C h W
          (∫ r, area l I r ∂ν) (∫ r, expense S b B H₀ Y a l r ∂ν) := by
  filter_upwards [selected_estimate hp hm hu₀ hα ha hd hd'] with x hx
  intro L H M m A t u h he hu hb φ hg ι κ _ _ Z D S Y a s l W b B H₀ C hc I hI
  let := prob_outcomes (squareBox he) (spinOrder _) φ hp hg.1
  exact normalize_step _ hc.cs hc.cl hc.symbol.cont (hx he hu hb hg hc I hI)

end Readout
end Hubbard.Electron

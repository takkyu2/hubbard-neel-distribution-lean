module

public import Hubbard.Chosen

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

def footprint (μ : Measure (Space X)) (s : Space X → ℝ) (l : ι → Space X → ℝ)
    (I : Config ι → Finset κ) :=
  ∑ σ, ((I σ).card:ℝ)*costMass μ (rayWeight s l σ)

def recorded (μ : Measure (Space X)) (s : Space X → ℝ) (l : ι → Space X → ℝ)
    (I : Config ι → Finset κ) (D : κ → Space X → ℝ) :=
  ∑ σ, chosen μ (rayWeight s l σ) (I σ) D

def stageCost (K C h W N A : ℝ) :=
  (K+2*C)*h*N + A/h + 2*C*(h⁻¹+1)*(W^2*A)

theorem sum_stage {β : Type} [Fintype β] {R N E F : β → ℝ} {A J h C K W : ℝ}
    (hJ : 0 < J) (hh : 0 < h) (hC : 0 ≤ C)
    (hR : ∀ σ, |R σ| ≤ (K+2*C)*h*N σ + E σ/J/h + 2*C*(h⁻¹+1)*F σ)
    (hE : ∑ σ, E σ ≤ J*A) (hF : ∑ σ, F σ ≤ W^2*A) :
    |∑ σ, R σ| ≤ stageCost K C h W (∑ σ, N σ) A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun σ _ => hR σ)).trans ?_)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,stageCost]
  have he := (div_le_iff₀ hJ).mpr (hE.trans_eq (mul_comm _ _))
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right he hh.le))
    (mul_le_mul_of_nonneg_left hF (by positivity))

variable {L : ℕ} {he : Even (L+3)} {φ : Ket (Site L)} {t u h C K : ℝ}
    {S₀ : Finset (Site L)} {s₀ : Space (Site L) → ℝ}
    {Y₀ : ι → Finset (Site L)} {l₀ : ι → Space (Site L) → ℝ}
    {Z₀ : κ → Finset (Site L)} {D₀ : κ → Space (Site L) → ℝ} {I : Config ι → Finset κ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)
local notation "μ₀" => outcomes Λ Ω φ p

/-- One selection step, before division by the exponential moment. -/
theorem read_step (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p))
    (ht : 0 < t) (hu : 0 < u) (hg : Ground Λ Ω t u φ) (hh : 0 < h)
    (hz : Overlap Z₀ W) (hs : Slope Λ S₀ s₀ b) (hb : 0 ≤ b) (hb' : b ≤ 1) (hbw : W*b ≤ 1)
    (hc : Cost Λ Y₀ a l₀ B H₀) (ha : ∀ j, W*|H₀*a j| ≤ 1)
    (cs : Continuous s₀) (cl : ∀ j, Continuous (l₀ j)) (hd : Supported Z₀ D₀ C)
    (hf : ∀ σ, Form Λ Ω p t u (energy Λ Ω t u φ) h ((I σ).card*h*K)
      (fun r => ∑ z ∈ I σ, D₀ z r)) :
    |recorded μ₀ s₀ l₀ I D₀| ≤ stageCost K C h W (footprint μ₀ s₀ l₀ I)
      (billTotal μ₀ S₀ b B H₀ Y₀ a s₀ l₀) := by
  let := prob_outcomes Λ Ω φ hp hg.1
  exact sum_stage (show 0 < t^2/u by positivity) hh hd.nonneg
    (fun σ => hd.chosen_bound hp hm hg.2.1 hg.1 hh (rayWeight_cont cs cl σ) (hf σ))
    (total_energy hm hu hg hs hb hb' hc cs cl)
    (hz.mismatches μ₀ hs hb hbw hc ha cs cl)

end Readout
end Hubbard.Electron

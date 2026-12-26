module

public import Hubbard.TiltedLaw
public import Hubbard.SelectedEstimate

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

/-- Conditional average over the decisions, holding the electronic record fixed. -/
def decisions (l : ι → Space X → ℝ) (F : Config ι → Space X → ℝ) (r : Space X) :=
  ∑ σ, choiceWeight l σ r ^ 2 * F σ r

omit [Fintype X] in
@[fun_prop] theorem decisions_cont (cl : ∀ j, Continuous (l j)) (cF : ∀ σ, Continuous (F σ)) :
    Continuous (decisions l F) := by
  unfold decisions
  exact continuous_finsetSum _ fun σ _ => ((choice_cont cl σ).pow 2).mul (cF σ)

omit [Fintype X] in
theorem decisions_mono (l : ι → Space X → ℝ) (r : Space X)
    (h : ∀ σ, F σ r ≤ P σ r) : decisions l F r ≤ decisions l P r :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (sq_nonneg _)

omit [Fintype X] in
theorem decisions_fixed (l : ι → Space X → ℝ) (f : Space X → ℝ) (r : Space X) :
    decisions l (fun _ => f) r = f r := by
  rw [decisions,← Finset.sum_mul,choice_total,one_mul]

omit [Fintype X] in
theorem decisions_sub (l : ι → Space X → ℝ) (F P : Config ι → Space X → ℝ) (r : Space X) :
    decisions l (fun σ x => F σ x - P σ x) r = decisions l F r - decisions l P r := by
  simp only [decisions,mul_sub,Finset.sum_sub_distrib]

omit [Fintype X] in
theorem decisions_marginal (l : ι → Space X → ℝ) (j : ι) (r : Space X) :
    decisions l (fun σ _ => if σ j then 1 else 0) r = probability (l j r) := by
  simp only [decisions,mul_ite,mul_one,mul_zero,choice_marginal]

theorem exponential_mean (μ : Measure (Space X)) [IsProbabilityMeasure μ]
    (cs : Continuous s) (cl : ∀ j, Continuous (l j)) (cF : ∀ σ, Continuous (F σ)) :
    (∑ σ, ∫ r, rayWeight s l σ r^2 * F σ r ∂μ) =
    Bias.moment μ s * ∫ r, decisions l F r ∂Bias.law μ s := by
  have hi σ : Integrable (fun r => rayWeight s l σ r^2 * F σ r) μ :=
    (((rayWeight_cont cs cl σ).pow 2).mul (cF σ)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun σ _ => hi σ),Bias.expect μ cs,
    mul_div_cancel₀ _ (Bias.positive μ cs).ne']
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  dsimp only
  rw [decisions,Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by rw [rayWeight_sq,mul_right_comm]

def area (l : ι → Space X → ℝ) (I : Config ι → Finset κ) :=
  decisions l (fun σ _ => ((I σ).card:ℝ))

def tests (l : ι → Space X → ℝ) (I : Config ι → Finset κ) (D : κ → Space X → ℝ) :=
  decisions l (fun σ r => ∑ z ∈ I σ, D z r)

def expense (S : Finset X) (b B H : ℝ) (Y : ι → Finset X) (a : ι → ℝ)
    (l : ι → Space X → ℝ) (r : Space X) :=
  16384*b^2*S.card + penalty B H * fee Y a l r

variable (μ : Measure (Space X)) [IsProbabilityMeasure μ]

omit [Fintype κ] in
theorem footprint_eq (cs : Continuous s) (cl : ∀ j, Continuous (l j)) (I : Config ι → Finset κ) :
    footprint μ s l I = Bias.moment μ s * ∫ r, area l I r ∂Bias.law μ s := by
  rw [footprint,area,← exponential_mean μ cs cl (fun _ => continuous_const)]
  exact Finset.sum_congr rfl fun σ _ => by rw [costMass,integral_mul_const,mul_comm]

omit [Fintype κ] in
theorem recorded_eq (cs : Continuous s) (cl : ∀ j, Continuous (l j))
    (I : Config ι → Finset κ) (cD : ∀ z, Continuous (D z)) :
    recorded μ s l I D = Bias.moment μ s * ∫ r, tests l I D r ∂Bias.law μ s := by
  rw [recorded,tests,← exponential_mean μ cs cl (fun σ =>
    continuous_finsetSum _ (fun z _ => cD z))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold chosen
  simp_rw [Finset.mul_sum]
  exact (integral_finsetSum _ (fun z _ =>
    (((rayWeight_cont cs cl σ).pow 2).mul (cD z)).integrable_of_hasCompactSupport
      (.of_compactSpace _))).symm

theorem billTotal_eq (cs : Continuous s) (S : Finset X) (b B H : ℝ)
    (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Space X → ℝ) :
    billTotal μ S b B H Y a s l =
    Bias.moment μ s * ∫ r, expense S b B H Y a l r ∂Bias.law μ s := by
  rw [Bias.expect μ cs,mul_div_cancel₀ _ (Bias.positive μ cs).ne']
  rfl

end Readout
end Hubbard.Electron

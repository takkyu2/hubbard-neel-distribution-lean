module

public import Hubbard.ActiveControl

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations IMS IMS.Frame
variable {X ι κ : Type} [Fintype ι] {l l' : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H W b C : ℝ} {S : Finset X}
    {D : κ → Space X → ℝ} {A A' : Finset ι} {U : Finset κ} {M : ι → Finset κ}
    {r : Space X}
variable [Fintype X] {ν : Measure (Space X)} [IsProbabilityMeasure ν]
    {I : Config ι → Finset κ}

def chance (ν : Measure (Space X)) (l : ι → Space X → ℝ) (i : ι) :=
  ∫ r, probability (l i r) ∂ν

omit [Fintype ι] [Fintype X] in
theorem chance_nn (ν : Measure (Space X)) (l : ι → Space X → ℝ) (i : ι) : 0 ≤ chance ν l i :=
  integral_nonneg (fun _ => (prob_bounds _).1)

theorem continuous_int {f : Space X → ℝ} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem int_tests (hl : ∀ j, Continuous (l j)) (hd : ∀ z, Continuous (D z))
    (I : Config ι → Finset κ) : Integrable (tests l I D) ν :=
  continuous_int (decisions_cont hl fun _ => continuous_finsetSum _ fun z _ => hd z)

theorem int_area (hl : ∀ j, Continuous (l j))
    (I : Config ι → Finset κ) : Integrable (area l I) ν :=
  continuous_int (decisions_cont hl fun _ => continuous_const)

omit [Fintype ι] in
theorem int_odds (hl : ∀ j, Continuous (l j)) (v : ι → ℝ) (A : Finset ι) :
    Integrable (fun r => ∑ i ∈ A, v i * probability (l i r)) ν :=
  continuous_int (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (probability_cont.comp (hl i)))

omit [Fintype ι] in
theorem odds_mean (hl : ∀ j, Continuous (l j)) (v : ι → ℝ) (A : Finset ι) :
    (∫ r, ∑ i ∈ A, v i * probability (l i r) ∂ν) = ∑ i ∈ A, v i * chance ν l i := by
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun r => v i * probability (l i r)) ν from
    (continuous_int (probability_cont.comp (hl i))).const_mul (v i))]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

def rate (ν : Measure (Space X)) (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Space X → ℝ)
    (A : Finset ι) := ∑ i ∈ A, (Y i).card * a i ^ 2 * chance ν l i

def charge (ν : Measure (Space X)) (S : Finset X) (b B H : ℝ) (Y : ι → Finset X)
    (a : ι → ℝ) (l : ι → Space X → ℝ) (A : Finset ι) :=
  16384*b^2*S.card + penalty B H * rate ν Y a l A

theorem expense_mean (hl : ∀ j, Continuous (l j)) (A : Finset ι) :
    (∫ r, expense S b B H Y (active A a) (react A l) r ∂ν) = charge ν S b B H Y a l A := by
  simp only [expense,fee_active]
  rw [integral_add (integrable_const _) ((int_odds hl (fun i => (Y i).card * a i^2) A).const_mul _),
    integral_const_mul (penalty B H),odds_mean hl (fun i => (Y i).card * a i^2)]
  simp [charge,rate]

def volume (ν : Measure (Space X)) (M : ι → Finset κ) (l : ι → Space X → ℝ)
    (A : Finset ι) := ∑ i ∈ A, (M i).card * chance ν l i

variable [DecidableEq κ] [DecidableEq ι]

omit [DecidableEq ι] in
theorem survive_mean (hl : ∀ j, Continuous (l j)) (U : Finset κ) (M : ι → Finset κ)
    (A : Finset ι) :
    (∫ r, area (react A l) (survive U M A) r ∂ν) ≤ U.card := by
  refine (integral_mono (int_area (react_cont hl A) _) (integrable_const (U.card:ℝ))
    (area_survive U M A _)).trans_eq ?_
  simp

theorem removed_mean (hl : ∀ j, Continuous (l j)) (U : Finset κ) (M : ι → Finset κ)
    (A A' : Finset ι) :
    (∫ r, area (react A' l) (removed U M A A') r ∂ν) ≤ volume ν M l (A' \ A) := by
  refine le_trans (integral_mono (int_area (react_cont hl A') _)
    (int_odds hl (fun i => (M i).card) (A' \ A)) ?_) (odds_mean hl _ _).le
  intro r
  refine (area_removed U M A A' _ r).trans_eq ?_
  exact sum_congr rfl fun i hi => by rw [react_eq _ _ _ (Finset.mem_sdiff.mp hi).1]

end Readout
end Hubbard.Electron

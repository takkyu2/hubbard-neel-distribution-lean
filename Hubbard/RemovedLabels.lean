module

public import Hubbard.ActiveCoins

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
variable [DecidableEq κ] [DecidableEq ι]

def blocked (M : ι → Finset κ) (A : Finset ι) (σ : Config ι) :=
  (A.filter fun i => σ i).biUnion M

def survive (U : Finset κ) (M : ι → Finset κ) (A : Finset ι) (σ : Config ι) :=
  U \ blocked M A σ

def removed (U : Finset κ) (M : ι → Finset κ) (A A' : Finset ι) (σ : Config ι) :=
  survive U M A σ \ survive U M A' σ

omit [Fintype ι] [DecidableEq ι] in
theorem survive_antitone (U : Finset κ) (M : ι → Finset κ) (h : A ⊆ A')
    (σ : Config ι) : survive U M A' σ ⊆ survive U M A σ :=
  sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left M (filter_subset_filter _ h))

omit [Fintype ι] in
theorem removed_subset (U : Finset κ) (M : ι → Finset κ) (A A' : Finset ι) (σ : Config ι) :
    removed U M A A' σ ⊆ blocked M (A' \ A) σ := by
  intro z hz
  simp only [removed,survive,blocked,Finset.mem_sdiff,mem_biUnion,mem_filter] at hz ⊢
  obtain ⟨⟨hu,hv⟩,hw⟩ := hz
  obtain ⟨j,⟨hj,hs⟩,hm⟩ := not_not.mp (fun hn => hw ⟨hu,hn⟩)
  exact ⟨j,⟨⟨hj,fun h => hv ⟨j,⟨h,hs⟩,hm⟩⟩,hs⟩,hm⟩

omit [DecidableEq ι] in
theorem area_survive (U : Finset κ) (M : ι → Finset κ) (A : Finset ι)
    (l : ι → Space X → ℝ) (r : Space X) :
    area l (survive U M A) r ≤ U.card := by
  rw [area,← decisions_fixed l (fun _ => (U.card:ℝ)) r]
  apply decisions_mono
  intro σ
  exact_mod_cast card_le_card (show survive U M A σ ⊆ U from sdiff_subset)

theorem area_removed (U : Finset κ) (M : ι → Finset κ) (A A' : Finset ι)
    (l : ι → Space X → ℝ) (r : Space X) :
    area l (removed U M A A') r ≤ ∑ j ∈ A' \ A, (M j).card * probability (l j r) := by
  rw [area,← decisions_pay l _ (fun j => ((M j).card:ℝ))]
  apply decisions_mono
  intro σ
  exact_mod_cast (card_le_card (removed_subset U M A A' σ)).trans card_biUnion_le

omit [DecidableEq ι] in
theorem tests_survive (U : Finset κ) (M : ι → Finset κ) (D : κ → Space X → ℝ)
    (h : ∀ i ∈ A, l i r = l' i r) :
    tests l (survive U M A) D r = tests l' (survive U M A) D r := by
  apply decisions_irrel h
  intro σ τ he
  have hσ : (A.filter fun i => σ i) = A.filter (fun i => τ i) :=
    filter_congr fun i hi => by rw [he _ hi]
  simp only [survive,blocked,hσ]

omit [DecidableEq ι] in
theorem tests_removed (U : Finset κ) (M : ι → Finset κ) (D : κ → Space X → ℝ)
    (ha : A ⊆ A') (h : ∀ i ∈ A', l i r = l' i r) :
    tests l (removed U M A A') D r =
      tests l' (survive U M A) D r - tests l' (survive U M A') D r := by
  rw [← tests_survive U M D (A:=A) (fun i hi => h i (ha hi)),← tests_survive U M D h]
  unfold tests
  rw [← decisions_sub]
  exact sum_congr rfl fun σ _ => congrArg _ (eq_sub_iff_add_eq.mpr
    (sum_sdiff (f:=fun z => D z r) (survive_antitone U M ha σ)))

end Readout
end Hubbard.Electron

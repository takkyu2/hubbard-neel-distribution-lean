module

public import Hubbard.DiscreteFlux

@[expose] public section
noncomputable section
open Classical Finset
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R Q B U V W : Finset X}
    {τ υ : X → X} {F : ℕ → Finset X} {i j n m : ℕ}


/-- An increasing sequence of accessible regions. Across a cut edge
away from a forbidden set, one more step suffices, and some marked
boundary in W must separate the endpoints. -/
structure Layers (S B W : Finset X) (τ : X → X) (F : ℕ → Finset X) : Prop where
  mono : Monotone F
  avoid : ∀ n, F n ⊆ S \ B
  jump : ∀ n, ∀ z ∈ wall S (F n) τ, z ∉ wall S B τ →
    z ∈ W ∧ z ∈ F (n+1) ∧ τ z ∈ F (n+1)

def fringe (S B : Finset X) (τ : X → X) (F : ℕ → Finset X) (n : ℕ) :=
  wall S (F n) τ \ wall S B τ

theorem Layers.disjoint (h : Layers S B W τ F) (hij : i < j) :
    Disjoint (fringe S B τ F i) (fringe S B τ F j) := by
  apply disjoint_left.mpr
  intro z hi hj
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hi
  obtain ⟨_,hu,hv⟩ := h.jump i z hz hz'
  have hr := (mem_filter.mp (mem_sdiff.mp hj).1).2.2
  exact hr (iff_of_true (h.mono hij hu) (h.mono hij hv))

theorem Layers.total (h : Layers S B W τ F) (T : Finset ℕ) :
    ∑ i ∈ T, (fringe S B τ F i).card ≤ W.card := by
  have ht : (T : Set ℕ).PairwiseDisjoint (fringe S B τ F) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact h.disjoint h'
    exact (h.disjoint h').symm
  rw [← card_biUnion ht]
  exact card_le_card (biUnion_subset.mpr fun i _ z hz =>
    (h.jump i z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2).1)



def perimeter (S R : Finset X) (τ υ : X → X) := (wall S R τ).card + (wall S R υ).card

theorem Layers.choose (h : Layers S B U τ F) (g : Layers S B V υ F) (hn : 0 < n) :
    ∃ i < n, n*perimeter S (F i) τ υ ≤ U.card + V.card + n*perimeter S B τ υ := by
  let a j := (fringe S B τ F j).card + (fringe S B υ F j).card
  obtain ⟨i,hi,hm⟩ := exists_min_image (range n) a (nonempty_range_iff.mpr hn.ne')
  have h₁ : n*a i ≤ U.card+V.card := by
    have ha := card_nsmul_le_sum (range n) a (a i) hm
    rw [card_range,smul_eq_mul] at ha
    refine ha.trans ?_
    unfold a
    rw [sum_add_distrib]
    exact add_le_add (h.total _) (g.total _)
  have h₂ : perimeter S (F i) τ υ ≤ a i + perimeter S B τ υ := by
    have h₃ : (wall S (F i) τ).card ≤ (fringe S B τ F i).card+(wall S B τ).card :=
      card_le_card_sdiff_add_card
    have h₄ : (wall S (F i) υ).card ≤ (fringe S B υ F i).card+(wall S B υ).card :=
      card_le_card_sdiff_add_card
    unfold perimeter a
    omega
  refine ⟨i,mem_range.mp hi,(Nat.mul_le_mul_left n h₂).trans ?_⟩
  rw [mul_add]
  exact Nat.add_le_add_right h₁ _


end Hubbard.Flux

module

public import Hubbard.StationaryPatch

@[expose] public section
noncomputable section
open Classical Finset
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R Q B U V W : Finset X}
    {τ υ : X → X} {F : ℕ → Finset X} {i j n m : ℕ}
variable {Y : Type} {q : X → Y} {A : X → X → Prop} {x y z : X}
variable {I : Type} {J : Finset I} {D : I → Finset X}


def traceAt (J : Finset I) (D : I → Finset X) (x : X) :=
  J.filter (fun j => x ∈ D j)

def region (J : Finset I) (D : I → Finset X) (q : X → Y) (x : X) : Y ⊕ Finset I :=
  if (traceAt J D x).Nonempty then .inr (traceAt J D x) else .inl (q x)

def untouched (S : Finset X) (J : Finset I) (D : I → Finset X) :=
  S \ J.biUnion D

def seams (S : Finset X) (J : Finset I) (D : I → Finset X) (τ : X → X) :=
  J.biUnion fun j => wall S (D j) τ

theorem mem_traceAt (j : I) : j ∈ traceAt J D x ↔ j ∈ J ∧ x ∈ D j :=
  mem_filter

theorem mem_untouched : x ∈ untouched S J D ↔ x ∈ S ∧ ¬(traceAt J D x).Nonempty := by
  simp [untouched,traceAt,Finset.Nonempty]

theorem region_eq : region J D q x = region J D q y ↔
    traceAt J D x = traceAt J D y ∧ ((traceAt J D x).Nonempty ∨ q x = q y) := by
  unfold region
  split_ifs with h g g
  · simp [h]
  · have h' : traceAt J D x ≠ traceAt J D y := fun e => g (e ▸ h)
    simp [h']
  · have h' : traceAt J D x ≠ traceAt J D y := fun e => h (e.symm ▸ g)
    simp [h']
  simp [not_nonempty_iff_eq_empty.mp h,not_nonempty_iff_eq_empty.mp g]



theorem region_separates (S B : Finset X) (J : Finset I) (D : I → Finset X)
    (τ : X → X) (q : X → Y) :
    Separates S B (untouched (S \ B) J D) (seams S J D τ) τ (region J D q) := by
  intro x hx hy he hs
  have ht : traceAt J D x = traceAt J D (τ x) := by
    ext j
    by_cases hj : j ∈ J
    · have hh : x ∈ D j ↔ τ x ∈ D j := by
        by_contra h
        exact hs (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨sdiff_subset hx,sdiff_subset hy,h⟩⟩)
      simp only [mem_traceAt,hj,hh]
    simp [mem_traceAt,hj]
  have hu : ¬(traceAt J D x).Nonempty := fun h => he (region_eq.mpr ⟨ht,.inl h⟩)
  exact ⟨mem_untouched.mpr ⟨hx,hu⟩,mem_untouched.mpr ⟨hy,ht ▸ hu⟩⟩

theorem region_size [DecidableEq I] [DecidableEq Y] (S B : Finset X) (J : Finset I)
    (D : I → Finset X) (q : X → Y) :
    ((untouched (S \ B) J D).image (region J D q)).card ≤ (S.image q).card := by
  apply le_trans _ (card_image_le (s:=S.image q) (f:=Sum.inl (β:=Finset I)))
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨ht,hn⟩ := mem_untouched.mp hx
  rw [region,if_neg hn]
  exact mem_image_of_mem _ (mem_image_of_mem _ (sdiff_subset ht))

theorem seams_cost (S : Finset X) (J : Finset I) (D : I → Finset X) (τ υ : X → X) :
    (seams S J D τ).card + (seams S J D υ).card ≤ ∑ j ∈ J, perimeter S (D j) τ υ := by
  simp only [perimeter,sum_add_distrib,seams]
  exact add_le_add card_biUnion_le card_biUnion_le


end Hubbard.Flux

module

public import Hubbard.PlanarLines

@[expose] public section
noncomputable section
open Classical Finset
open XY hiding single energy term
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R Q B U V W : Finset X}
    {τ υ : X → X} {F : ℕ → Finset X} {i j n m : ℕ}


theorem wall_area (S R : Finset X) (h : Function.Injective τ)
    (he : (R.filter (fun x => τ x ∉ R)).card ≤ n) :
    (wall S R τ).card ≤ 2*n := by
  let T := wall S R τ
  have h₀ : (T ∩ R).card ≤ n := by
    apply le_trans _ he
    apply card_le_card
    intro x hx
    obtain ⟨hu,hv⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hv,fun hw => (mem_filter.mp hu).2.2 (iff_of_true hv hw)⟩
  have h₁ : (T \ R).card ≤ (R \ R.image τ).card := by
    apply card_le_card_of_injOn τ _ h.injOn
    intro x hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨of_not_not fun hw => (mem_filter.mp hu).2.2 (iff_of_false hv hw),?_⟩
    rintro h'
    obtain ⟨y,hy,he⟩ := mem_image.mp h'
    exact hv (h he ▸ hy)
  have h₂ : (R.image τ \ R).card ≤ n := by
    refine le_trans (card_le_card (t:=(R.filter fun x => τ x ∉ R).image τ) ?_)
      (card_image_le.trans he)
    intro x hx
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hv⟩)
  have h₃ := card_sdiff_add_card_inter R (R.image τ)
  rw [inter_comm] at h₃
  have h₄ := card_sdiff_add_card_inter (R.image τ) R
  rw [card_image_of_injective _ h] at h₄
  have h₅ := card_sdiff_add_card_inter T R
  change T.card ≤ _
  omega



variable {I : Type}

theorem union_wall (S : Finset X) (J : Finset I) (D : I → Finset X) (τ : X → X) :
    wall S (J.biUnion D) τ ⊆ seams S J D τ := by
  intro x hx
  obtain ⟨h,h',hn⟩ := mem_filter.mp hx
  by_contra hh
  have he j (hj : j ∈ J) : x ∈ D j ↔ τ x ∈ D j := by
    by_contra he'
    exact hh (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨h,h',he'⟩⟩)
  apply hn
  rw [mem_biUnion,mem_biUnion]
  exact exists_congr fun j => and_congr_right (he j)

theorem union_perimeter (S : Finset X) (J : Finset I) (D : I → Finset X) (τ υ : X → X) :
    perimeter S (J.biUnion D) τ υ ≤ ∑ j ∈ J, perimeter S (D j) τ υ :=
  (Nat.add_le_add (card_le_card (union_wall ..))
    (card_le_card (union_wall ..))).trans (seams_cost S J D τ υ)

theorem proj_union {Z : Type} [DecidableEq Z] (J : Finset I) (D : I → Finset X) (p : X → Z) :
    ((J.biUnion D).image p).card ≤ ∑ j ∈ J, ((D j).image p).card := by
  refine le_trans (card_le_card (t:=J.biUnion fun j => (D j).image p) ?_) card_biUnion_le
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ hi⟩


open Electron Electron.Readout LocalTurn.Tile Signal
variable {L n m b j k l d : ℕ} {z o x y : Site L} {S B R : Finset (Site L)}
    {τ υ : Site L → Site L} {i : Signal.Index}
variable {I Y : Type} {J : Finset I} {D : I → Finset (Site L)} {q : Site L → Y}


theorem east_size (S : Finset (Site L)) (o : Site L) (k : ℕ) :
    (wall S (points o k) east).card ≤ 2*k := by
  apply wall_area S _ (shift_inj (1,0))
  refine le_trans (card_le_card (t:=(range k).image (fun j : ℕ => node o (k-1) j)) ?_)
    (card_image_le.trans_eq (card_range _))
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  obtain ⟨v,hv,rfl⟩ := in_square.mp hx
  obtain ⟨hi,hj⟩ := in_grid.mp hv
  have hn : ¬v.1+1 < k := fun h => ht (by
    change east (node o v.1 v.2) ∈ _
    rw [east_node];exact node_mem _ h hj)
  exact mem_image.mpr ⟨v.2,mem_range.mpr hj,by rw [show k-1 = v.1 by omega];rfl⟩

theorem north_size (S : Finset (Site L)) (o : Site L) (k : ℕ) :
    (wall S (points o k) north).card ≤ 2*k := by
  apply wall_area S _ (shift_inj (0,1))
  refine le_trans (card_le_card (t:=(range k).image (fun i : ℕ => node o i (k-1))) ?_)
    (card_image_le.trans_eq (card_range _))
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  obtain ⟨v,hv,rfl⟩ := in_square.mp hx
  obtain ⟨hi,hj⟩ := in_grid.mp hv
  have hn : ¬v.2+1 < k := fun h => ht (by
    change north (node o v.1 v.2) ∈ _
    rw [north_node];exact node_mem _ hi h)
  exact mem_image.mpr ⟨v.1,mem_range.mpr hi,by rw [show k-1 = v.2 by omega];rfl⟩

theorem square_perimeter (S : Finset (Site L)) (o : Site L) (k : ℕ) :
    perimeter S (points o k) east north ≤ 4*k := by
  exact (Nat.add_le_add (east_size S o k) (north_size S o k)).trans (by omega)


end Hubbard.Flux

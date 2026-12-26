module

public import Hubbard.PlanarPatch
public import Hubbard.SlideFlux

@[expose] public section
noncomputable section
open Classical Finset
open XY hiding single energy term
namespace Hubbard.Flux
open Electron Electron.Readout LocalTurn.Tile Signal
variable {L n m b j k l d : ℕ} {z o x y : Site L} {S B R : Finset (Site L)}
    {τ υ : Site L → Site L} {i : Signal.Index}
variable {I Y : Type} {J : Finset I} {D : I → Finset (Site L)} {q : Site L → Y}


def east (x : Site L) := shift (1,0) x
def north (x : Site L) := shift (0,1) x

theorem east_node (x : Site L) (i j : ℕ) :
    east (node x i j) = node x (i+1) j := by
  simp [east,shift,walk,node,add_assoc,Prod.mk_add_mk]

theorem north_node (x : Site L) (i j : ℕ) :
    north (node x i j) = node x i (j+1) := by
  simp [north,shift,walk,node,add_assoc,Prod.mk_add_mk]

theorem node_mem (o : Site L) {i j k : ℕ} (hi : i < k) (hj : j < k) :
    node o i j ∈ points o k :=
  in_square.mpr ⟨(i,j),in_grid.mpr ⟨hi,hj⟩,rfl⟩

theorem projection₁ (x : Site L) (k : ℕ) :
    (points x k).image Prod.fst ⊆ (range k).image fun i : ℕ => x.1 + (i : Coord L) := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv,rfl⟩ := in_square.mp hz
  exact mem_image.mpr ⟨v.1,mem_range.mpr (in_grid.mp hv).1,rfl⟩

theorem projection₂ (x : Site L) (k : ℕ) :
    (points x k).image Prod.snd ⊆ (range k).image fun i : ℕ => x.2 + (i : Coord L) := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hv,rfl⟩ := in_square.mp hz
  exact mem_image.mpr ⟨v.2,mem_range.mpr (in_grid.mp hv).2,rfl⟩

theorem projections (x : Site L) (k : ℕ) :
    ((points x k).image Prod.fst).card ≤ k ∧ ((points x k).image Prod.snd).card ≤ k :=
  ⟨(card_le_card (projection₁ x k)).trans (card_image_le.trans_eq (card_range _)),
    (card_le_card (projection₂ x k)).trans (card_image_le.trans_eq (card_range _))⟩



theorem clean_coord (u : Coord L) {F : Finset (Coord L)} (hk : k ≤ L+3) (h : F.card < k) :
    ∃ i < k, u+(i : Coord L) ∉ F := by
  by_contra! hb
  have hh : (range k).card ≤ F.card := by
    apply card_le_card_of_injOn (fun i : ℕ => u+(i : Coord L))
    · exact fun i hi => hb i (mem_range.mp hi)
    intro i hi j hj he
    have e := congrArg ZMod.val (add_left_cancel he)
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hk),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hk)] at e
  rw [card_range] at hh
  exact h.not_ge hh

theorem clean_row (o : Site L) (hk : k ≤ L+3) (h : (B.image Prod.snd).card < k) :
    ∃ j < k, ∀ i : ℕ, node o i j ∉ B := by
  obtain ⟨j,hj,hu⟩ := clean_coord o.2 hk h
  exact ⟨j,hj,fun i hi => hu (mem_image_of_mem Prod.snd hi)⟩

theorem clean_column (o : Site L) (hk : k ≤ L+3) (h : (B.image Prod.fst).card < k) :
    ∃ i < k, ∀ j : ℕ, node o i j ∉ B := by
  obtain ⟨i,hi,hu⟩ := clean_coord o.1 hk h
  exact ⟨i,hi,fun j hj => hu (mem_image_of_mem Prod.fst hj)⟩



theorem along {i : ℕ} {P : ℕ → Prop} (hi : i < k) (hj : j < k)
    (hs : ∀ a, a+1 < k → (P a ↔ P (a+1))) : P i ↔ P j := by
  have h (l : ℕ) (hl : l < k) : P 0 ↔ P l := by
    induction l with
    | zero => rfl
    | succ l ih => exact (ih (by omega)).trans (hs l hl)
  exact (h _ hi).symm.trans (h j hj)

/-- One intact row suffices to estimate lost area via the vertical boundary. -/
theorem area_by_row (hj : j < k) (hr : ∀ i < k, node o i j ∈ R) :
    (points o k \ R).card ≤ (wall (points o k) R north).card*k := by
  let U := (wall (points o k) R north).image Prod.fst
  have hs : points o k \ R ⊆ U ×ˢ (points o k).image Prod.snd := by
    intro x hx
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hx
    apply mem_product.mpr
    refine ⟨?_,mem_image_of_mem _ hp⟩
    obtain ⟨v,hv,rfl⟩ := in_square.mp hp
    obtain ⟨h₁,h₂⟩ := in_grid.mp hv
    by_contra hc
    apply hp'
    apply (along (P:=fun a => node o v.1 a ∈ R) h₂ hj ?_).mpr (hr _ h₁)
    intro a ha
    by_contra h'
    have ht : node o v.1 a ∈ wall (points o k) R north := by
      rw [wall,mem_filter,north_node]
      exact ⟨node_mem _ h₁ (by omega),node_mem _ h₁ ha,h'⟩
    exact hc (mem_image.mpr ⟨_,ht,rfl⟩)
  apply (card_le_card hs).trans
  rw [card_product]
  exact Nat.mul_le_mul card_image_le (projections _ _).2


end Hubbard.Flux

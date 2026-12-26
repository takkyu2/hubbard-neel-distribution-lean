module

public import Hubbard.PlanarPerimeter

@[expose] public section
noncomputable section
open Classical Finset
open XY hiding single energy term
namespace Hubbard.Flux
open Electron Electron.Readout LocalTurn.Tile Signal
variable {L n m b j k l d : ℕ} {z o x y : Site L} {S B R : Finset (Site L)}
    {τ υ : Site L → Site L} {i : Signal.Index}
variable {I Y : Type} {J : Finset I} {D : I → Finset (Site L)} {q : Site L → Y}


theorem travel_row {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : ∀ i < k, node o i j ∈ R) :
    travels (beside east north) R (node o a j) (node o b j) := by
  intro P hp hs
  apply (along (P:=fun i => P (node o i j)) ha hb ?_).mp hp
  intro i hi
  exact ⟨fun hu => hs _ hu _ (h _ hi) (.inr (.inl (east_node ..))),
         fun hu => hs _ hu _ (h _ (by omega)) (.inr (.inr (.inl (east_node ..))))⟩

theorem intact {j : ℕ} (hj : j < k)
    (h : ∀ i : ℕ, node o i j ∉ B ∪ J.biUnion D) :
    ∀ i < k, node o i j ∈ eligible (points o k) B J D := by
  intro i hi
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨node_mem _ hi hj,fun e =>
    h i (mem_union.mpr (.inl e))⟩,fun e => h i (mem_union.mpr (.inr e))⟩

theorem Patch.area {j : ℕ} (hj : j < k)
    (h : ∀ i : ℕ, node o i j ∉ B ∪ J.biUnion D)
    (p : Patch (points o k) B J D q east north (node o 0 j) b n R) :
    (points o k \ R).card ≤ perimeter (points o k) R east north*k := by
  have hs t (ht : t < k) := p.covers (node o t j) (travel_row (Nat.zero_le j |>.trans_lt hj)
    ht (intact hj h))
  exact (area_by_row hj hs).trans (Nat.mul_le_mul_right k (Nat.le_add_left _ _))



theorem choose_row [DecidableEq Y] (hL : k ≤ L+3)
    (hh : ((B ∪ J.biUnion D).image Prod.snd).card < k)
    (hb : ((points o k).image q).card ≤ b) (hn : 0 < n) :
    ∃ j < k, ∃ R, node o 0 j ∈ eligible (points o k) B J D ∧
      Patch (points o k) B J D q east north (node o 0 j) b n R ∧
        (points o k \ R).card ≤ perimeter (points o k) R east north*k := by
  obtain ⟨j,hj,h⟩ := clean_row o hL hh
  have h₀ := intact hj h 0 (by omega)
  obtain ⟨R,p⟩ := select_patch J D east north (mem_sdiff.mp h₀).1 hb hn
  exact ⟨j,hj,R,h₀,p,p.area hj h⟩



variable {N : Finset I} {W : I → ℕ}

def SquareList (J : Finset I) (D : I → Finset (Site L)) (W : I → ℕ) :=
  ∀ i ∈ J, ∃ x, D i = points x (W i)

theorem SquareList.shadow (h : SquareList J D W) :
    ((J.biUnion D).image Prod.snd).card ≤ ∑ i ∈ J, W i := by
  apply (proj_union ..).trans
  refine sum_le_sum fun i hi => ?_
  obtain ⟨x,he⟩ := h i hi
  rw [he]
  exact (projections ..).2

theorem SquareList.surface (h : SquareList J D W) (S : Finset (Site L)) :
    ∑ j ∈ J, perimeter S (D j) east north ≤ 4*∑ i ∈ J, W i := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨x,he⟩ := h i hi
  rw [he]
  exact square_perimeter ..

theorem choose_grid [DecidableEq Y] (hL : k ≤ L+3)
    (hN : SquareList N D W) (hJ : SquareList J D W)
    (hh : (∑ i ∈ N, W i) + (∑ i ∈ J, W i) < k)
    (hb : ((points o k).image q).card ≤ b) (hn : 0 < n) :
    ∃ j < k, ∃ R, node o 0 j ∈ eligible (points o k) (N.biUnion D) J D ∧
      Patch (points o k) (N.biUnion D) J D q east north (node o 0 j) b n R ∧
      (points o k \ R).card ≤ perimeter (points o k) R east north*k ∧
      n*perimeter (points o k) R east north ≤
        4*(∑ i ∈ J, W i) + n*(4*∑ i ∈ N, W i) := by
  have hh' : ((N.biUnion D ∪ J.biUnion D).image Prod.snd).card < k := by
    rw [image_union]
    exact ((card_union_le ..).trans (Nat.add_le_add hN.shadow hJ.shadow)).trans_lt hh
  obtain ⟨j,hj,R,hr,hp,ha⟩ := choose_row hL hh' hb hn
  exact ⟨j,hj,R,hr,hp,ha,hp.surface.trans (Nat.add_le_add (hJ.surface _)
    (Nat.mul_le_mul_left n ((union_perimeter ..).trans (hN.surface _))))⟩


end Hubbard.Flux

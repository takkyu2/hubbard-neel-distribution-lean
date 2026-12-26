module

public import Hubbard.IntactRow

@[expose] public section
noncomputable section
open Classical Finset
open XY hiding single energy term grid
namespace Hubbard.Flux
open Electron Electron.Readout Signal
open LocalTurn.Tile hiding grid
variable {L n m b j k l d : ℕ} {z o x y : Site L} {S B R : Finset (Site L)}
    {τ υ : Site L → Site L} {i : Signal.Index}
variable {I Y : Type} {J : Finset I} {D : I → Finset (Site L)} {q : Site L → Y}
variable {s : ℕ} {v : Signal.Index}


def cellOrigin (o : Site L) (s : ℕ) (v : Signal.Index) :=
  walk o (v.1*s,v.2*s)

def address (o : Site L) (s : ℕ) (x : Site L) : Signal.Index :=
  ((x-o).1.val/s,(x-o).2.val/s)

theorem address_walk (o : Site L) (s : ℕ) {v : Signal.Index}
    (hv : v ∈ grid k) (hk : k ≤ L+3) :
    address o s (walk o v) = (v.1/s,v.2/s) := by
  obtain ⟨hi,hj⟩ := in_grid.mp hv
  simp [address,walk,node,ZMod.val_natCast_of_lt (hi.trans_le hk),
    ZMod.val_natCast_of_lt (hj.trans_le hk)]

theorem address_mem {s : ℕ} (hs : 0 < s) (hk : k ≤ n*s) (hL : k ≤ L+3)
    (hx : x ∈ points o k) : address o s x ∈ grid n := by
  obtain ⟨v,hv,rfl⟩ := in_square.mp hx
  rw [address_walk _ _ hv hL]
  obtain ⟨hi,hj⟩ := in_grid.mp hv
  exact in_grid.mpr ⟨(Nat.div_lt_iff_lt_mul hs).mpr (hi.trans_le hk),
    (Nat.div_lt_iff_lt_mul hs).mpr (hj.trans_le hk)⟩

theorem address_card (o : Site L) {s : ℕ} (hs : 0 < s) (hk : k ≤ n*s) (hL : k ≤ L+3) :
    ((points o k).image (address o s)).card ≤ n^2 := by
  rw [← grid_size]
  exact card_le_card (image_subset_iff.mpr fun _ hx => address_mem hs hk hL hx)

theorem address_cell {s : ℕ} (hs : 0 < s) (hL : k ≤ L+3) (hx : x ∈ points o k) :
    x ∈ points (cellOrigin o s (address o s x)) s := by
  obtain ⟨v,hv,rfl⟩ := in_square.mp hx
  rw [address_walk _ _ hv hL]
  apply in_square.mpr
  refine ⟨(v.1%s,v.2%s),in_grid.mpr ⟨Nat.mod_lt _ hs,Nat.mod_lt _ hs⟩,?_⟩
  rw [cellOrigin,walk_walk]
  congr 1
  exact Prod.ext (Nat.div_add_mod' _ _) (Nat.div_add_mod' _ _)



theorem tile_inside (o : Site L) (s : ℕ) (hv : v ∈ grid n) :
    points (cellOrigin o s v) s ⊆ points o (n*s) := by
  intro x hx
  obtain ⟨w,hw,rfl⟩ := in_square.mp hx
  exact in_square.mpr ⟨digit s v w,digit_inside hv hw,(walk_walk o (v.1*s,v.2*s) w).symm⟩

theorem tile_address (hv : v ∈ grid n) (hL : n*s ≤ L+3)
    (hx : x ∈ points (cellOrigin o s v) s) : address o s x = v := by
  obtain ⟨w,hw,rfl⟩ := in_square.mp hx
  have hh : walk (cellOrigin o s v) w = walk o (digit s v w) := walk_walk ..
  rw [hh,address_walk _ _ (digit_inside hv hw) hL]
  obtain ⟨hi,hj⟩ := in_grid.mp hw
  have hs : 0 < s := by omega
  simp only [digit,mul_comm _ s,Nat.mul_add_div hs,Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hj,add_zero,Prod.mk.eta]

theorem tile_disjoint (o : Site L) (hL : n*s ≤ L+3) :
    (grid n : Set Signal.Index).PairwiseDisjoint fun v => points (cellOrigin o s v) s := by
  intro u hu v hv hne
  exact disjoint_left.mpr fun _ h₁ h₂ => hne
    ((tile_address hu hL h₁).symm.trans (tile_address hv hL h₂))



theorem tile_union (o : Site L) (hs : 0 < s) (hL : n*s ≤ L+3) :
    (grid n).biUnion (fun v => points (cellOrigin o s v) s) = points o (n*s) := by
  exact Subset.antisymm (biUnion_subset.mpr fun _ hv => tile_inside o s hv)
    (fun x hx => mem_biUnion.mpr ⟨_,address_mem hs le_rfl hL hx,address_cell hs hL hx⟩)

theorem tile_sum {M : Type} [AddCommMonoid M] (o : Site L) (hs : 0 < s)
    (hL : n*s ≤ L+3) (f : Site L → M) :
    ∑ x ∈ points o (n*s), f x = ∑ v ∈ grid n, ∑ x ∈ points (cellOrigin o s v) s, f x := by
  rw [← tile_union o hs hL,sum_biUnion (tile_disjoint o hL)]

theorem tile_block (o : Site L) (hs : 0 < s) (hL : n*s ≤ L+3) (f : Site L → ℝ) :
    Signal.block o (n*s) f = (1/(n:ℝ)^2)*∑ v ∈ grid n, Signal.block (cellOrigin o s v) s f := by
  simp only [Signal.block,tile_sum o hs hL f,← mul_sum,Nat.cast_mul,mul_pow,one_div,
    mul_inv, mul_assoc]


end Hubbard.Flux

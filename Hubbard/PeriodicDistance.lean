module

public import Hubbard.SquarePartition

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
variable {t : ℕ}


def Near (s : ℕ) (x y : Site L) :=
  ∃ v ∈ grid (s+1), ∃ w ∈ grid (s+1), walk x v = walk y w

theorem zero_grid (s : ℕ) : 0 ∈ grid (s+1) := in_grid.mpr (by simp)

theorem Near.refl (x : Site L) (s : ℕ) : Near s x x :=
  ⟨0,zero_grid s,0,zero_grid s,rfl⟩

theorem Near.symm (h : Near s x y) : Near s y x := by
  obtain ⟨v,hv,w,hw,he⟩ := h
  exact ⟨w,hw,v,hv,he.symm⟩

theorem Near.mono (h : Near s x y) (hle : s ≤ t) : Near t x y := by
  obtain ⟨v,hv,w,hw,he⟩ := h
  exact ⟨v,grid_mono (by omega) hv,w,grid_mono (by omega) hw,he⟩

theorem grid_step {w : Signal.Index} (hv : v ∈ grid (s+1)) (hw : w ∈ grid (t+1)) :
    v+w ∈ grid (s+t+1) := by
  rw [in_grid] at hv hw ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem Near.add (h : Near s x y) (g : Near t y z) : Near (s+t) x z := by
  obtain ⟨v,hv,w,hw,he⟩ := h
  obtain ⟨p,hp,q,hq,hg⟩ := g
  refine ⟨v+p,grid_step hv hp,w+q,grid_step hw hq,?_⟩
  rw [← walk_walk,he,walk_walk,add_comm w p,← walk_walk,hg,walk_walk,add_comm]

theorem near_shift (x : Site L) (hv : v ∈ grid (s+1)) : Near s x (walk x v) :=
  ⟨v,hv,0,zero_grid _,by rw [walk_walk,add_zero]⟩

theorem near_points (h : y ∈ points x s) : Near s x y := by
  obtain ⟨v,hv,rfl⟩ := in_square.mp h
  exact near_shift _ (grid_mono (by omega) hv)

theorem near_pair (hx : x ∈ points o s) (hy : y ∈ points o s) : Near s x y := by
  obtain ⟨v,hv,rfl⟩ := in_square.mp hx
  obtain ⟨w,hw,rfl⟩ := in_square.mp hy
  exact ⟨w,grid_mono (by omega) hw,v,grid_mono (by omega) hv,
    by rw [walk_walk,walk_walk,add_comm]⟩

theorem near_beside (h : beside east north x y) : Near 1 x y := by
  have he (x : Site L) : Near 1 x (east x) := near_shift x (in_grid.mpr (by decide))
  have hn (x : Site L) : Near 1 x (north x) := near_shift x (in_grid.mpr (by decide))
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact Near.refl _ _
  · exact he _
  · exact (he _).symm
  · exact hn _
  exact (hn _).symm



def retreat (x : Site L) (s : ℕ) := x - ((s : Coord L),(s : Coord L))

theorem retreat_corner (x : Site L) (s : ℕ) : walk (retreat x s) (s,s) = x := by
  simp [retreat,walk,node]

def hood (x : Site L) (s : ℕ) := points (retreat x s) (2*s+1)

theorem Near.cover (h : Near s x y) : y ∈ hood x s := by
  obtain ⟨v,hv,w,hw,he⟩ := h
  let r : Signal.Index := (s+v.1-w.1,s+v.2-w.2)
  rw [in_grid] at hv hw
  have hr : r+w = (s,s)+v := Prod.ext (by simp [r];omega) (by simp [r];omega)
  apply in_square.mpr
  refine ⟨r,in_grid.mpr (by unfold r;dsimp;omega),?_⟩
  apply shift_inj w
  rw [shift,shift,walk_walk,hr,← walk_walk,retreat_corner,he]

theorem hood_card (x : Site L) (s : ℕ) : (hood x s).card ≤ (2*s+1)^2 :=
  le_trans (card_image_le (s:=grid (2*s+1))) (grid_size _).le



theorem in_hood : y ∈ hood x s ↔ Near s x y := by
  refine ⟨?_,Near.cover⟩
  intro h
  obtain ⟨v,hv,rfl⟩ := in_square.mp h
  let a : Signal.Index := (v.1-s,v.2-s)
  let b : Signal.Index := (s-v.1,s-v.2)
  rw [in_grid] at hv
  have he : v+b = (s,s)+a := Prod.ext (by simp [a,b];omega) (by simp [a,b];omega)
  refine ⟨a,in_grid.mpr (by unfold a;dsimp;omega),b,in_grid.mpr (by unfold b;dsimp;omega),?_⟩
  rw [walk_walk,he,← walk_walk (retreat x s),retreat_corner]

theorem hood_nest (h : Near s x y) (ht : s+k ≤ t) : hood y k ⊆ hood x t :=
  fun _ hu => ((h.add (in_hood.mp hu)).mono ht).cover

theorem points_nest (h : Near s x y) (ht : s+k ≤ t) : points y k ⊆ hood x t :=
  fun _ hu => ((h.add (near_points hu)).mono ht).cover


end Hubbard.Flux

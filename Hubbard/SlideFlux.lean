module

public import Hubbard.ShiftFlux

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal
variable {n L l j k d : ℕ} {z o : Site L} {s t : Signal.Index} {W : Finset (Site L)}

def shift (s : Signal.Index) (z : Site L) := walk z s

@[simp] theorem shift_zero : shift 0 (L:=L) = id := by
  funext z
  simp [shift,walk,LocalTurn.Tile.node]

theorem shift_inj (s : Signal.Index) : Function.Injective (shift s (L:=L)) :=
  fun _ _ h => add_right_cancel h

theorem shift_box (s : Signal.Index) (z : Site L) (l : ℕ) :
    (points z l).image (shift s) = points (shift s z) l := by
  ext y
  have h (v : Signal.Index) : shift s (walk z v) = walk (shift s z) v := by
    simp only [shift,walk_walk,add_comm s v]
  simp only [mem_image,in_square]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,(h v).symm⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨_,⟨v,hv,rfl⟩,h v⟩

def slide (z : Site L) (s : Signal.Index) (l d : ℕ) := points (walk z (d • s)) l

theorem slide_step (z : Site L) (s : Signal.Index) (l i : ℕ) :
    (slide z s l i).image (shift s) = slide z s l (i+1) := by
  simp only [slide,shift_box,shift,walk_walk,add_smul,one_smul]

theorem slide_subset (h : ∀ i ≤ d, points (walk z (i • s)) l ⊆ W)
    (hl : 0 < l) (hd : d ≤ l) :
    Current W (transport (slide z s l) d (1/l)) (shift s) True (1/l) := by
  refine moving_current h (fun _ _ => (shift_inj s).injOn) (fun i _ => slide_step _ _ _ i)
    (by positivity) ?_
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < (l:ℝ)),mul_one]
  exact_mod_cast hd

theorem slide_eval (h : ∀ i ≤ d, points (walk z (i • s)) l ⊆ W)
    (f : Site L → ℝ) :
    pairing W (transport (slide z s l) d (1/l)) (shift s) f f =
      (l:ℝ) * (Signal.block (walk z (d • s)) l f - Signal.block z l f) := by
  rw [transport_flux (U:=slide z s l) h (fun _ _ => (shift_inj s).injOn) (fun i _ => slide_step _ _ _ i)]
  have he : slide z s l 0 = points z l := by
    rw [slide,zero_smul,show walk z 0 = z from congrFun shift_zero z]
  rw [he,slide,Signal.block,Signal.block]
  by_cases hl : l = 0
  · simp [hl]
  field_simp
  <;> ring

end Hubbard.Flux

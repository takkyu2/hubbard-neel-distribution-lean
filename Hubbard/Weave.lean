module

public import Hubbard.WalkSquare

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}

abbrev Line (m : ℕ) := Fin (m+1)
abbrev Net (m : ℕ) := Line m × Line m

def pin (m j : ℕ) : Line m := ⟨min j m,by omega⟩

def tip (m j : ℕ) : Net m := (pin m j,pin m j)

def arms (m j : ℕ) : Finset (Net m) :=
  ({pin m j} ×ˢ univ) ∪ (univ ×ˢ {pin m j})

theorem in_arms {i : Net m} : i ∈ arms m j ↔ i.1 = pin m j ∨ i.2 = pin m j := by
  simp only [arms,mem_union,mem_product,mem_singleton,mem_univ,true_and,and_true]

theorem arm_strips (hr : r ≤ m+1) : Strips (arms m) r (2*(m+1)) := by
  constructor
  · intro j _
    apply (card_union_le _ _).trans
    simp [Line,two_mul]
  intro i
  have hi : (range r).filter (fun j => i ∈ arms m j) ⊆ {i.1.val,i.2.val} := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    rw [mem_range] at hj
    have h : (pin m j).val = j := min_eq_left (by omega)
    rcases in_arms.mp he with he|he <;> simp [he,h]
  exact (card_le_card hi).trans (by
    by_cases he : i.1.val = i.2.val <;> simp [he])

def glide (i j : Line m) (k : ℕ) : Line m :=
  ⟨min (i.val+k) (max j.val (i.val-k)),by omega⟩

@[simp] theorem glide_start (i j : Line m) : glide i j 0 = i := by
  apply Fin.ext
  simp [glide]

@[simp] theorem glide_end (i j : Line m) : glide i j m = j := by
  apply Fin.ext
  simp only [glide]
  omega

def neighbors (i j : Line m) : Prop := i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

theorem glide_neighbors (i j : Line m) (k : ℕ) : neighbors (glide i j k) (glide i j (k+1)) := by
  simp only [glide,neighbors]
  omega

end Hubbard.Weave

module

public import Hubbard.MeshEdge

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}
variable {o z : Site L} {p : Plane} {he : Even (L+3)} {s t : Signal.Index}
  {w : Space (Site L)}
variable {ι : Type} [Fintype ι] {E : ι → Edge n L} {B N : ℕ} {F : ι → Space (Site L) → ℝ}

def Copies (v : ι → Site L) (B : ℕ) : Prop :=
  ∀ y, (univ.filter (fun i => v i = y)).card ≤ B

theorem Copies.support {v : ι → Site L} (h : Copies v B) (z : Site L) (l : ℕ) :
    (univ.filter fun i => z ∈ points (v i) l).card ≤ l^2 * B := by
  let D := fun q : Signal.Index =>
    univ.filter (fun i => v i = z - ((q.1:Coord L),(q.2:Coord L)))
  have hs : (univ.filter fun i => z ∈ points (v i) l) ⊆ (Signal.grid l).biUnion D := by
    intro i hi
    obtain ⟨q,hq,he⟩ := in_square.mp (mem_filter.mp hi).2
    refine mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact eq_sub_iff_add_eq.mpr he
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (g:=fun _ => B) fun q _ => h (z-((q.1:Coord L),(q.2:Coord L)))).trans_eq
  rw [sum_const,grid_size,smul_eq_mul]

def Multiplicity (E : ι → Edge n L) (B : ℕ) := Copies (fun i => (E i).o) B

theorem Multiplicity.bound (h : Multiplicity E B) (z : Site L) :
    (Record.Cube.labels (fun i => (E i).sites) z).card ≤ (side n)^2 * B :=
  by
    have eq : Record.Cube.labels (fun i => (E i).sites) z =
        univ.filter (fun i => z ∈ points (E i).o (side n)) := by
      ext i
      simp only [Record.Cube.mem_labels,Edge.sites,mem_filter,mem_univ,true_and]
    rw [eq]
    exact Copies.support (v:=fun i => (E i).o) h z (side n)

theorem Multiplicity.overlap (h : Multiplicity E B) (hb : 1 ≤ B) (hl : side n ≤ L+3) :
    Overlap (fun i => (E i).sites) (((side n)^2*B:ℕ):ℝ) := by
  refine ⟨by positivity,fun i => ?_,fun z =>
    Nat.cast_le.mpr (h.bound z)⟩
  rw [Edge.sites,nodes_card _ hl]
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hb)

theorem symbols (h : UniformMesh c σ n r) (he : Even (L+3))
    (hL : side n ≤ L+3) (hx : logSize n x) (p : Plane) (E : ι → Edge n L) :
    ∀ᶠ N : ℕ in atTop, ∃ F : ι → Space (Site L) → ℝ, ∀ i, (E i).symbol he p x c N (F i) := by
  filter_upwards [eventually_all.mpr fun i => (E i).available h he hL hx p] with N hN
  exact Classical.axiomOfChoice hN

omit [Fintype ι] in
theorem edge_supported (hf : ∀ i, (E i).symbol he p x c N (F i)) :
    Supported (fun i => (E i).sites) F (major n) :=
  ⟨(exp_pos _).le,fun i => (hf i).1.dep,fun i => (hf i).1.cont,fun i => (hf i).2.1⟩

theorem edge_sum (hm : Multiplicity E B) (hl : side n ≤ L+3)
    (hn : 0 < N) (hf : ∀ i, (E i).symbol he p x c N (F i)) (U : Finset ι) :
    Averaged he U.card (pathSize n) ((side n)^2) ((side n)^2*B)
      (major n) x (fun w => (↑(∑ i ∈ U, F i w):ℂ)) :=
  grid_subset hn p.unit (fun i => (hf i).1) hm.bound
    (fun i => (nodes_card (E i).o hl).le) U

end Hubbard.Weave

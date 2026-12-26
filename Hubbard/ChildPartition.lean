module

public import Hubbard.FiniteFrames

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave
open LocalTurn.Tile hiding grid
open XY hiding single energy term Near grid
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}

open Flux

variable {T U V : Rule} {he : Even (L+3)}

variable {W : Rule} {z₁ : Site L}

variable {S : ℕ → Rule} {φ : ℕ → ℝ} {j₀ j₁ j₂ : ℕ}

variable {M₀ : Mesh} {X : Type} {W₀ : Finset X} {g₀ : X → Site L}
  {P₀ : Site L → Prop} {d₀ : ℕ}

variable {A : Stage} {B₁ : Allowance} {Z G : Finset (Site L)} {v₁ : Plane}

variable {sh : ℕ × Signal.Index} {M₁ M₂ M₃ : Finset (ℕ × Signal.Index)}


abbrev Label := ℕ × Signal.Index

def lanes (A : Stage) (j : ℕ) := 64*2^(A.rank-j)
def sheet (A : Stage) (j : ℕ) : Finset Label :=
  (grid (lanes A j)).image (Prod.mk j)
def book (A : Stage) (k l : ℕ) := (Icc k l).biUnion (sheet A)
def edge (sh : Label) : ℕ := 2^sh.1
def corner (A : Stage) (o : Site L) (sh : Label) :=
  cellOrigin (retreat o (32*A.D)) (edge sh) sh.2
def tile (A : Stage) (o : Site L) (sh : Label) :=
  points (corner A o sh) (edge sh)

theorem in_sheet : sh ∈ sheet A j ↔ sh.1 = j ∧ sh.2 ∈ grid (lanes A j) := by
  simp [sheet,Prod.ext_iff,eq_comm,and_comm]

theorem in_book : sh ∈ book A k l ↔
    k ≤ sh.1 ∧ sh.1 ≤ l ∧ sh.2 ∈ grid (lanes A sh.1) := by
  simp [book,mem_biUnion,in_sheet,and_assoc]

theorem sheet_size (A : Stage) (j : ℕ) : (sheet A j).card = (lanes A j)^2 :=
  by
    rw [sheet,card_image_of_injective _ (show Function.Injective (Prod.mk j : Signal.Index → Label) from fun _ _ h => (Prod.mk.inj h).2),grid_size]

theorem lanes_mul (hj : j ≤ A.rank) : lanes A j * 2^j = 64*A.D := by
  rw [lanes,mul_assoc,← pow_add,Nat.sub_add_cancel hj,Stage.D]

theorem edge_D (hj : sh.1 ≤ A.rank) : edge sh ≤ A.D :=
  Nat.pow_le_pow_right (by decide) hj

theorem tile_inside_arena (hj : j ≤ A.rank) (h : sh ∈ sheet A j) (o : Site L) :
    tile A o sh ⊆ arena o A.D := by
  obtain ⟨he,hs⟩ := in_sheet.mp h
  have h₁ : edge sh = 2^j := by rw [edge,he]
  simpa only [tile,corner,h₁,arena,lanes_mul hj] using
    tile_inside (retreat o (32*A.D)) (2^j) hs

theorem tiles_disjoint (g : Geometry A L) (hj : j ≤ A.rank) (o : Site L) :
    (sheet A j : Set Label).PairwiseDisjoint (tile A o) := by
  intro a ha b hb hn
  obtain ⟨e₁,h₁⟩ := in_sheet.mp ha
  obtain ⟨e₂,h₂⟩ := in_sheet.mp hb
  have hL := (lanes_mul hj).le.trans g.size
  have ht := tile_disjoint (retreat o (32*A.D)) hL h₁ h₂
    (fun h => hn (Prod.ext (e₁.trans e₂.symm) h))
  simpa only [Function.onFun,tile,corner,edge,e₁,e₂] using ht

theorem in_tile (g : Geometry A L) (hj : j ≤ A.rank) (hy : y₀ ∈ arena o A.D) :
    ∃ t ∈ sheet A j, y₀ ∈ tile A o t := by
  have ha := address_mem (by positivity : 0 < 2^j) (lanes_mul hj).ge g.size
    (o:=retreat o (32*A.D)) hy
  refine ⟨(j,address (retreat o (32*A.D)) (2^j) y₀),in_sheet.mpr ⟨rfl,ha⟩,?_⟩
  exact address_cell (by positivity : 0 < 2^j) g.size (o:=retreat o (32*A.D)) hy

end Hubbard.Compass

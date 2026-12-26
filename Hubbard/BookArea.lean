module

public import Hubbard.BufferedPin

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


def Stage.highBook (A : Stage) := book A A.splitAt A.top
def Stage.middleBook (A : Stage) := book A A.middle (A.splitAt-1)
def Stage.allBook (A : Stage) := book A A.middle A.top
def covered (A : Stage) (o : Site L) (M : Finset Label) := M.biUnion (tile A o)
def lowList (A : Stage) (M : Finset Label) := M.filter fun sh => sh.1 ≤ A.fine
def highList (A : Stage) (M : Finset Label) := M.filter fun sh => A.fine < sh.1
def bill (M : Finset Label) := ∑ sh ∈ M, edge sh

theorem listed (A : Stage) (o : Site L) (M : Finset Label) :
    SquareList M (tile A o) edge := fun sh _ => ⟨corner A o sh,rfl⟩

theorem bill_split (A : Stage) (M : Finset Label) :
    bill (lowList A M) + bill (highList A M) = bill M := by
  simpa only [bill,lowList,highList,not_le] using
    sum_filter_add_sum_filter_not M (fun sh => sh.1 ≤ A.fine) edge

theorem Geometry.first_cut (g : Geometry A L) : A.bottom ≤ A.splitAt :=
  g.order.trans (g.second.trans (g.third.trans g.fourth))

theorem Geometry.top (g : Geometry A L) : A.bottom ≤ A.top :=
  g.first_cut.trans (g.fifth.trans g.last)

theorem book_cut (g : Geometry A L) : A.highBook ⊆ A.allBook := by
  intro t ht
  obtain ⟨h₁,h₂⟩ := in_book.mp ht
  exact in_book.mpr ⟨g.fourth.trans h₁,h₂⟩

def stamp (A : Stage) (o : Site L) :=
  address (retreat o (32*A.D)) (2^A.top)

theorem stamp_close (g : Geometry A L) (hy : y₀ ∈ arena o A.D) (hz : z₀ ∈ arena o A.D)
    (he : stamp A o y₀ = stamp A o z₀) : Flux.Near (2^A.top) y₀ z₀ := by
  have h₁ := address_cell (by positivity : 0 < 2^A.top) (o:=retreat o (32*A.D)) g.size hy
  have h₂ := address_cell (by positivity : 0 < 2^A.top) (o:=retreat o (32*A.D)) g.size hz
  unfold stamp at he
  rw [he] at h₁
  exact near_pair h₁ h₂

theorem stamp_count (g : Geometry A L) (o : Site L) :
    ((arena o A.D).image (stamp A o)).card ≤ (lanes A A.top)^2 :=
  address_card _ (by positivity : 0 < 2^A.top) (lanes_mul g.child.le).ge g.size

theorem covered_area (g : Geometry A L) (h : M₁ ⊆ A.allBook) (o : Site L) :
    (covered A o M₁).card ≤ bill M₁ * 2^A.top := by
  refine (card_biUnion_le).trans ?_
  rw [bill,sum_mul]
  refine sum_le_sum fun t ht => ?_
  have hw := (in_book.mp (h ht)).2.1
  rw [tile,nodes_card _ ((edge_D (hw.trans g.child.le)).trans g.width),sq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hw)

end Hubbard.Compass

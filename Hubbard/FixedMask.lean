module

public import Hubbard.BookArea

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


structure Mask (A : Stage) (B₁ : Allowance) (o : Site L) (M : Finset Label) where
  root : Site L
  Z : Finset (Site L)
  canopy : Canopy (arena o A.D) (covered A o (lowList A M)) Z (highList A M)
    (tile A o) Prod.fst (stamp A o) root A.fine A.top B₁.labels B₁.rounds
  area : (arena o A.D \ Z).card ≤ perimeter (arena o A.D) Z east north * (64*A.D)
  cost : B₁.rounds * perimeter (arena o A.D) Z east north ≤
    4*bill (highList A M) + B₁.rounds * (4*bill (lowList A M))

structure MapBudget (A : Stage) (B₁ : Allowance) (L : ℕ) : Prop where
  geom : Geometry A L
  count : (lanes A A.top)^2 ≤ B₁.labels
  pos : 0 < B₁.rounds

structure Cheap (A : Stage) (M : Finset Label) : Prop where
  scope : M ⊆ A.highBook
  total : bill M < 64*A.D

/-- No record is an argument of the construction. In particular,
all records sharing an upper list use the very same origin and mask. -/
def maskOf (g : MapBudget A B₁ L) (o : Site L) (h : Cheap A M₁) : Mask A B₁ o M₁ :=
  Classical.choice (by
    have hh := (bill_split A M₁).le.trans_lt h.total
    obtain ⟨j,hj,Z,hr,hp,ha,hb⟩ := choose_grid (o:=retreat o (32*A.D))
      g.geom.size (listed A o (lowList A M₁)) (listed A o (highList A M₁)) hh
      ((stamp_count g.geom o).trans g.count) g.pos
    refine ⟨⟨_,Z,⟨g.geom.last,hr,hp,?_,?_,fun _ hy _ hz => stamp_close g.geom hy hz⟩,ha,hb⟩⟩
    · intro t ht
      obtain ⟨ht,hf⟩ := mem_filter.mp ht
      exact ⟨hf,(in_book.mp (h.scope ht)).2.1⟩
    exact fun t _ _ hx _ hy => near_pair hx hy)

variable {N₀ : Mask A B₁ o M₁}

def Mask.core (N : Mask A B₁ o M₁) := N.Z \ covered A o (highList A M₁)

theorem Mask.in_arena (N : Mask A B₁ o M₁) : N.Z ⊆ arena o A.D :=
  N.canopy.region.safe.trans sdiff_subset

theorem Mask.root_in (N : Mask A B₁ o M₁) : N.root ∈ arena o A.D :=
  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp N.canopy.root).1).1

theorem Mask.root_safe (N : Mask A B₁ o M₁) (ht : sh ∈ M₁) :
    N.root ∉ tile A o sh := by
  intro he
  obtain ⟨hu,hv⟩ := mem_sdiff.mp N.canopy.root
  rcases le_or_gt sh.1 A.fine with h|h
  · exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨sh,mem_filter.mpr ⟨ht,h⟩,he⟩)
  exact hv (mem_biUnion.mpr ⟨sh,mem_filter.mpr ⟨ht,h⟩,he⟩)

end Hubbard.Compass

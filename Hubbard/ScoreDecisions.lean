module

public import Hubbard.ChildTails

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

open Cascade
variable [Fintype ι] {O : ι → Site L} {i₀ : ι} {u₀ : ι × Label}

variable {d₁ : Deck A B₁ O q} {z₂ : Issue A ι}

open MeasureTheory
variable {μ ν : Measure (Space (Site L))}

open Counts
variable {κ : Type} {W₁ : Finset κ} {a₁ : κ → Site L} {ev : κ → Set (Space (Site L))}


def origin (A : Stage) (O : ι → Site L) (t : Issue A ι) := whereAt A O (checkAt t)
def batchAt (A : Stage) (ι : Type) [Fintype ι] (j : ℕ) :=
  (intermediate A ι).filter (fun t => lengthLog A t = logEdge j)

theorem slice_layer (h : z₂ ∈ batchAt A ι j) : checkAt z₂ ∈ layer A ι j := by
  have he : z₂.2.val.1 = j := logEdge_inj (mem_filter.mp h).2
  rw [← he]
  exact checkAt_in _

theorem Separate.batchAt (h : Separate A O) (g : Geometry A L)
    (hj : j ∈ band A) :
    Samples A O j (Compass.batchAt A ι j) (origin A O) (flagged A O) := by
  have hi := (mem_Icc.mp hj).2
  refine ⟨g.band_low hj,hi,?_,?_,?_⟩
  · intro a ha b hb hn
    exact h.layers g hi (slice_layer ha) (slice_layer hb) (checkAt_injective.ne hn)
  · intro t _
    exact ⟨t.1,(arena_near (corner_in g t.2.property (O t.1))).mono (by omega)⟩
  intro t ht
  have he : t.2.val.1 = j := logEdge_inj (mem_filter.mp ht).2
  exact congrArg (fun l => A.loss l (origin A O t)) he

theorem VolumeBudget.issues (v : VolumeBudget A) (ι : Type) [Fintype ι] :
    Cascade.Bulk A.x (Fintype.card ι) (Fintype.card (Issue A ι)) 3 := by
  rw [Cascade.Bulk,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left v.total (by positivity)

theorem VolumeBudget.parts (v : VolumeBudget A) (ι : Type) [Fintype ι] (j : ℕ) :
    Cascade.Bulk A.x (Fintype.card ι) (batchAt A ι j).card 3 :=
  (Nat.cast_le.mpr (card_le_univ _)).trans (v.issues ι)

theorem levels_count (v : VolumeBudget A) (ι : Type) [Fintype ι] :
    (((intermediate A ι).image (lengthLog A)).card:ℝ) ≤ powR A.x (1/10000) := by
  have hs : (intermediate A ι).image (lengthLog A) ⊆ (band A).image logEdge :=
    image_subset_iff.mpr fun t _ => mem_image_of_mem logEdge (band_in t)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_image_le)
  exact hh.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (by
    norm_num [priceFactor] : (1:ℝ) ≤ priceFactor 11)).trans v.mult)

structure TailBudget (A : Stage) : Prop where
  volume : VolumeBudget A
  packing : (Compass.packing:ℝ) ≤ Cascade.small A.x
  rising : ∀ j, A.bridge ≤ j → 2*(3*A.x+1) ≤ costAt j
  sites : (128*(A.D:ℝ))^2 ≤ powR A.x 3

theorem Children.decisions [DecidableEq ι] [Nonempty ι] (h : Children A O μ)
    (v : TailBudget A) (g : Calibrated A L) (hs : Separate A O)
    (d₁ : Deck A B₁ O q) :
    Decisions μ A.x (Fintype.card ι) (intermediate A ι) (lengthLog A)
      (charge d₁) (flagged A O) := by
  have hc := v.volume
  have hp (z : Issue A ι) := penalty_regular g (d₁ z.1) z.2.property
  refine ⟨hc.huge,by exact_mod_cast Fintype.card_pos (α:=ι),fun z _ => hc.width _ (band_in z),
    fun z hz => hc.upper _ (band_in z) (in_intermediate.mp hz),
    fun z => (hp z).1,fun z => (hp z).2,?_,hc.issues ι,levels_count hc ι,?_⟩
  · intro z hz r hr
    exact penalty_success (d₁ z.1) (in_intermediate.mp hz)
      (g.geom.fifth.trans g.geom.last) hr
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have hj := band_in z
  exact (hs.batchAt g.geom hj).scale g h (hc.parts ι _)
    (hc.upper _ hj (in_intermediate.mp hz))
    (v.rising _ (g.geom.third.trans (mem_Icc.mp hj).1)) v.packing

end Hubbard.Compass

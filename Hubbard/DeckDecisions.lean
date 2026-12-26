module

public import Hubbard.TicketWitness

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

variable {N : Mask A B₁ (O i₀) M₁} {Y : Finset (Site L)}

variable [DecidableEq ι]


abbrev Deck (A : Stage) (B₁ : Allowance) (O : ι → Site L) (q : Plane) :=
  ∀ i, Pick A B₁ (O i) q

abbrev Issue (A : Stage) (ι : Type) := ι × ↥A.allBook

def checkAt (z : Issue A ι) : ι × Label := (z.1,z.2.val)

def intermediate (A : Stage) (ι : Type) [Fintype ι] :=
  (univ : Finset (Issue A ι)).filter fun z => z.2.val.1 < A.splitAt

def owned (A : Stage) (i : ι) :=
  (univ : Finset (Issue A ι)).filter fun z => z.1 = i

def zone (A : Stage) (o : Site L) (t : Label) :=
  if t.1 < A.splitAt then tile A o t else arena o A.D

def barrier (A : Stage) (O : ι → Site L) (i : ι) (z : Issue A ι) :=
  if z.1 = i then zone A (O i) z.2.val else ∅

def charge (d : Deck A B₁ O q) (z : Issue A ι) := penalty (d z.1) z.2.val

def flagged (A : Stage) (O : ι → Site L) (z : Issue A ι) :=
  lost A (O z.1) z.2.val

def domain (d : Deck A B₁ O q) (i : ι) := lot (d i)
def island (d : Deck A B₁ O q) (i : ι) := kept (d i)
def readout (d : Deck A B₁ O q) (i : ι) : Flux.Probe (domain d i) A.n A.D := reading (d i)

variable {d₁ : Deck A B₁ O q} {z₂ : Issue A ι} {π₀ : Config (Issue A ι)}

omit [DecidableEq ι] in
theorem in_intermediate : z₂ ∈ intermediate A ι ↔ z₂.2.val.1 < A.splitAt := by
  simp [intermediate]

theorem in_owned : z₂ ∈ owned A i₀ ↔ z₂.1 = i₀ := by simp [owned]

theorem outside_intermediate : z₂ ∈ univ \ intermediate A ι ↔ z₂.2.val ∈ A.highBook := by
  obtain ⟨_,hh,ht⟩ := in_book.mp z₂.2.property
  simp [Finset.mem_sdiff,in_intermediate,Stage.highBook,in_book,hh,ht]

theorem no_cut (h : noticed (owned A i₀) (charge d₁) π₀ R)
    {U : Finset (Site L)} (hy : y₀ ∈ survive U (barrier A O i₀) univ π₀)
    (hs : sh ∈ A.allBook) (ht : y₀ ∈ zone A (O i₀) sh) :
    penalty (d₁ i₀) sh R < 3/4 := by
  let z : Issue A ι := (i₀,⟨sh,hs⟩)
  by_contra! hn
  have hc := h z (in_owned.mpr rfl) hn
  exact (Finset.mem_sdiff.mp hy).2
    (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hc⟩,by simpa [barrier,z] using ht⟩)

theorem Geometry.cut_pos (g : Geometry A L) : 0 < A.splitAt := by
  have hs := g.span
  have ht : 1 ≤ side A.n := one_le_pow₀ g.large.one
  have hh : 0 < A.bridge := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hs
    omega
  exact hh.trans_le (g.third.trans g.fourth)

theorem no_high (g : Geometry A L) (h : noticed (owned A i₀) (charge d₁) π₀ R)
    (hy : y₀ ∈ survive (island d₁ i₀) (barrier A O i₀) univ π₀)
    (hs : sh ∈ A.highBook) : penalty (d₁ i₀) sh R < 3/4 := by
  have hm := (in_book.mp hs).1
  apply no_cut h hy (book_cut g hs)
  rw [zone,ite_eq_right (not_lt.mpr hm)]
  exact lot_in _ (kept_lot _ (Finset.mem_sdiff.mp hy).1)

theorem no_middle (g : Geometry A L) (h : noticed (owned A i₀) (charge d₁) π₀ R)
    (hy : y₀ ∈ survive (island d₁ i₀) (barrier A O i₀) univ π₀)
    (hs : sh ∈ A.middleBook) (ht : y₀ ∈ tile A (O i₀) sh) :
    penalty (d₁ i₀) sh R < 3/4 := by
  obtain ⟨hl,hh,hg⟩ := in_book.mp hs
  have hv : sh.1 < A.splitAt := by have := g.cut_pos;omega
  apply no_cut h hy (in_book.mpr ⟨hl,hv.le.trans (g.fifth.trans g.last),hg⟩)
  rwa [zone,ite_eq_left hv]

end Hubbard.Compass

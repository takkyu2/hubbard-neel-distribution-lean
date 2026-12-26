module

public import Hubbard.SensorMultiplicity
public import Hubbard.AngularEvent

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


structure VolumeBudget (A : Stage) : Prop where
  huge : Huge A.x
  per : (64*(A.D:ℝ))^2 ≤ powR A.x (2+1/1000000)
  sites : (257*(A.D:ℝ))^2 ≤ powR A.x (2001/1000)
  width : ∀ j ∈ band A, 8/100*A.x ≤ logEdge j
  upper : ∀ j ∈ band A, j < A.splitAt → logEdge j ≤ 94/100*A.x
  lower : ∀ j ∈ band A, A.splitAt ≤ j → 94/100*A.x ≤ logEdge j
  broad : (23:ℝ)^2 ≤ Cascade.small A.x
  mult : ((band A).card:ℝ)*priceFactor 11 ≤ Cascade.small A.x
  sensitivity : ∀ j ∈ band A,
    4*(3+4*A.C*(side (A.strict j).mesh:ℝ)^2) ≤ halfSmall A.x * A.width j
  total : (A.allBook.card:ℝ) ≤ powR A.x 3

theorem Stage.exp (A : Stage) : Real.exp A.x = A.D :=
  Real.exp_log (by exact_mod_cast A.D_pos)

theorem VolumeBudget.one (v : VolumeBudget A) : 1 ≤ Cascade.small A.x := by
  linarith only [v.broad]

theorem Separate.plots (h : Separate A O) (v : VolumeBudget A)
    (g : Geometry A L) (d₁ : Deck A B₁ O q) :
    Plots (domain d₁) A.n A.D A.x (Fintype.card ι) (macroSet A O) 1 := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,le_rfl,g.large.one⟩
  · rw [A.exp]
    linarith [Nat.cast_nonneg (α:=ℝ) A.D]
  · intro i
    exact ⟨by positivity,(show ((lot (d₁ i)).card:ℝ) ≤ (64*A.D)^2 by
      exact_mod_cast lot_card g (d₁ i)).trans v.per⟩
  · intro i y hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,parent_inside g d₁ i hy⟩

  · have ht : Degree univ (perParent (domain d₁) A.n) 1 := by
      apply Spaced.degree h
      intro i _ y hy
      exact ((in_hood.mp (parent_inside g d₁ i hy)).mono (by omega)).cover
    exact fun y => (ht y).trans v.one
  · rw [Nat.cast_one]
    apply Spaced.degree h
    intro i _ y hy
    exact ((arena_near (lot_in (d₁ i) hy)).mono (by omega)).cover
  apply le_trans _ (mul_le_mul_of_nonneg_left v.sites (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)))
  exact_mod_cast macro_card A O

def sizeOfTile (A : Stage) (z : Issue A ι) : ℝ := (edge z.2.val:ℝ)^2

def lengthLog (A : Stage) (z : Issue A ι) : ℝ := logEdge z.2.val.1

theorem exp_edge (j : ℕ) : exp (logEdge j) = ((2^j:ℕ):ℝ) := exp_log (by positivity)

omit [Fintype ι] in
theorem exp_length (z : Issue A ι) : exp (lengthLog A z) = edge z.2.val :=
  exp_edge _

omit [Fintype ι] in
theorem tile_power (z : Issue A ι) : sizeOfTile A z = exp (2*lengthLog A z) := by
  rw [two_mul,exp_add,exp_length,← sq]
  rfl

omit [Fintype ι] in
theorem VolumeBudget.tile_lower (v : VolumeBudget A) (z : Issue A ι) :
    powR A.x (16/100) ≤ sizeOfTile A z := by
  rw [tile_power,powR,exp_le_exp,lengthLog]
  linarith only [v.width _ (band_in z)]

theorem VolumeBudget.tile_upper [DecidableEq ι] (v : VolumeBudget A)
    (hz : z₂ ∈ univ \ intermediate A ι) :
    powR A.x (188/100) ≤ sizeOfTile A z₂ := by
  rw [tile_power,powR,exp_le_exp,lengthLog]
  linarith only [v.lower _ (band_in z₂) (in_book.mp (outside_intermediate.mp hz)).1]

end Hubbard.Compass

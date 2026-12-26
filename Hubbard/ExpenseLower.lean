module

public import Hubbard.ExpectedExpenses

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


def localCost (A : Stage) (O : ι → Site L) (R : Space (Site L)) (i : ι) : ℕ :=
  A.D * (A.n^24 * bill (flawed A (O i) R) +
    A.n^540 * bill (lowList A (flawed A (O i) R))) + A.n^6 * (damage A O i R).card

def expense (A : Stage) (O : ι → Site L) (R : Space (Site L)) :=
  (A.D:ℝ) * (chargeTo A O A.top 24 R + chargeTo A O A.fine 540 R) + damageCost A O R

theorem not_favorable (h : ¬ Favorable A O i₀ R) : A.D^2 ≤ localCost A O R i₀ := by
  by_contra! he
  unfold localCost at he
  have hh := show A.D * (A.n^24 * bill (flawed A (O i₀) R) +
    A.n^540 * bill (lowList A (flawed A (O i₀) R))) < A.D^2 from
    lt_of_le_of_lt (Nat.le_add_right _ _) he
  rw [sq] at hh
  have := Nat.lt_of_mul_lt_mul_left hh
  exact h ⟨⟨by omega,by omega⟩,by omega⟩

theorem expense_eq (g : Geometry A L) (R : Space (Site L)) (O : ι → Site L) :
    expense A O R = ∑ i, (localCost A O R i:ℝ) := by
  rw [expense,chargeTo,chargeTo,damageCost,← affected_count,length_total,length_total]
  simp only [low_eq g,Flux.common,Flux.tally,mul_sum,
    ← Finset.sum_add_distrib,localCost,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  rfl

theorem expense_large (g : Geometry A L)
    (hh : ¬Fintype.card ι ≤ 2*(readyParents A O R).card) :
    (Fintype.card ι:ℝ)*(A.D:ℝ)^2/2 ≤ expense A O R := by
  let U := univ \ readyParents A O R
  have hu : Fintype.card ι ≤ 2*U.card := by
    rw [show U.card = Fintype.card ι-(readyParents A O R).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]]
    omega
  have hm (i) (hi : i ∈ U) : (A.D:ℝ)^2 ≤ (localCost A O R i:ℝ) := by
    exact_mod_cast not_favorable fun h => (Finset.mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [expense_eq g]
  refine le_trans ?_ ((sum_le_sum hm).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)))
  rw [sum_const,nsmul_eq_mul,div_le_iff₀ (by norm_num)]
  have ht : (Fintype.card ι:ℝ) ≤ 2*U.card := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (A.D:ℝ))]

theorem expense_nn (g : Geometry A L) (O : ι → Site L) (R : Space (Site L)) :
    0 ≤ expense A O R := by
  rw [expense_eq g]
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Additional explicit arithmetic conditions needed for induction. -/
structure Prepared (A : Stage) (B₁ : Allowance) (L : ℕ) : Prop where
  stage : StageReady A B₁ L
  count : ChoiceBound A
  top : Margin A A.top 24
  fine : Margin A A.fine 540

end Hubbard.Compass

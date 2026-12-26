module

public import Hubbard.ParentTransfer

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


/-- A finite starting family, needed only up to the last initialization rank b.
The radius allowance shrinks by exactly 128 times the side. -/
def Within (H b j : ℕ) (W : Finset κ) (a : κ → Site L) : Prop :=
  ∃ (r : ℕ) (ι : Type) (F : Finset ι) (x : ι → Site L),
    2*H ≤ r ∧ r ≤ b ∧ j ≤ r ∧ F.Nonempty ∧ Flux.Spaced F x (1024*2^r) ∧
    F.card*costAt r ≤ W.card*costAt j ∧
    ∀ t ∈ W, ∃ i ∈ F, Flux.Near (128*(2^r-2^j)) (x i) (a t)

def Admissible (H b j : ℕ) (W : Finset κ) (a : κ → Site L) :=
  b < j ∨ Within H b j W a

theorem admissible_root {b : ℕ} (hj : 2*H ≤ j) (hw : W₁.Nonempty)
    (hs : Flux.Spaced W₁ a₁ (1024*2^j)) : Admissible H b j W₁ a₁ := by
  rcases lt_or_ge b j with h|h
  · exact Or.inl h
  exact Or.inr ⟨j,_,W₁,a₁,hj,h,le_rfl,hw,hs,le_rfl,fun t ht => ⟨t,ht,Flux.Near.refl _ _⟩⟩

theorem needed_nonempty [Nonempty ι] (hn : needed A (Fintype.card ι) j ≤ W₁.card) :
    W₁.Nonempty := by
  have hk : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hh : 0 < (W₁.card:ℝ) := lt_of_lt_of_le (mul_pos hk (exp_pos _)) hn
  exact card_pos.mp (by exact_mod_cast hh)

variable {b₀ : ℕ} {I₀ : Finset ι}

omit [Fintype ι] in
theorem Admissible.child (h : Admissible H b₀ A.rank I₀ O)
    (hmin : b₀ < A.rank → 2*H ≤ A.bottom) (hj : A.bottom ≤ j) (hj' : j < A.rank)
    (hw : W₁.Nonempty) (hs : Flux.Spaced W₁ a₁ (1024*2^j))
    (hn : needed A I₀.card j ≤ W₁.card)
    (hr : ∀ t ∈ W₁, ∃ i ∈ I₀, Flux.Near (64*A.D) (O i) (a₁ t)) :
    Admissible H b₀ j W₁ a₁ := by
  rcases h with h|⟨r,τ,F,x,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  · exact admissible_root ((hmin h).trans hj) hw hs
  refine Or.inr ⟨r,τ,F,x,h₁,h₂,hj'.le.trans h₃,h₄,h₅,h₆.trans ?_,?_⟩
  · change targetCost A I₀.card ≤ _
    rw [← needed_mul A _ j]
    exact mul_le_mul_of_nonneg_right hn (exp_pos _).le
  intro t ht
  obtain ⟨i,hi,h₈⟩ := hr t ht
  obtain ⟨k,hk,h₉⟩ := h₇ i hi
  refine ⟨k,hk,(h₉.add h₈).mono ?_⟩
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ A.rank from hj')
  have hf := Nat.pow_le_pow_right (by decide : 0 < 2) h₃
  rw [pow_succ] at he
  unfold Stage.D
  omega

end Hubbard.Compass

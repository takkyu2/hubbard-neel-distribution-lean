module

public import Hubbard.GrowingFamilies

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

variable {b₀ N cut : ℕ} {I₀ : Finset ι}


/-- The rules and test widths are fixed once, before induction on the rank. -/
structure Atlas where
  F : Finset Plane
  h : ℝ
  C : ℝ
  strict : ℕ → Rule
  width : ℕ → ℝ

def Atlas.loss (P : Atlas) (j : ℕ) (o : Site L) :=
  bad (P.strict j) P.F P.C (P.h/16) (P.width j) (2^j) o

def Atlas.tail (P : Atlas) (μ : Measure (Space (Site L))) (j : ℕ) (W : Finset κ)
    (a : κ → Site L) :=
  μ.real (joint W (fun t => P.loss j (a t))) ≤ exp (-(W.card*costAt j))

def Atlas.start (P : Atlas) (N H b : ℕ) (μ : Measure (Space (Site L))) : Prop :=
  ∀ j, N ≤ j → j ≤ H → ∀ {κ : Type} (W : Finset κ) (a : κ → Site L),
    Flux.Spaced W a (1024*2^j) → Within H b j W a → P.tail μ j W a

def Atlas.advances (P : Atlas) (N H b L : ℕ) : Prop :=
  ∀ j, H < j → 128*2^j ≤ L+3 →
    ∃ (A : Stage) (B₁ : Allowance), A.rank = j ∧ A.strict A.rank = A.target ∧
      (∀ i (o : Site L), A.loss i o = P.loss i o) ∧ Prepared A B₁ L ∧
      N ≤ A.bottom ∧ (b < A.rank → 2*H ≤ A.bottom)

variable {P : Atlas}

theorem Atlas.propagate (h : Transfers cut μ) (hc : cut ≤ H) (hb : H ≤ b₀)
    (h₀ : P.start N H b₀ μ) (h₁ : P.advances N H b₀ L) :
    ∀ j, N ≤ j → 128*2^j ≤ L+3 → ∀ {κ : Type} (W : Finset κ) (a : κ → Site L),
      W.Nonempty → Flux.Spaced W a (1024*2^j) → Admissible H b₀ j W a → P.tail μ j W a := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hs κ W a hw ha hh
    rcases le_or_gt j H with hl|hl
    · exact h₀ j hj hl W a ha (hh.resolve_left (not_lt.mpr (hl.trans hb)))
    obtain ⟨A,B₁,rfl,hu,he,g,hm,hb'⟩ := h₁ j hl hs
    let : Nonempty W := nonempty_coe_sort.mpr hw
    have step : Children A (fun i : W => a i) μ := by
      intro l hlow htop τ U y near sp num
      have lt := lt_of_le_of_lt htop g.stage.fund.geom.child
      have fit : 128*2^l ≤ L+3 :=
        (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by decide) lt.le)).trans hs
      have ne := needed_nonempty num
      rw [Fintype.card_coe] at num
      have adm := hh.child hb' hlow lt ne sp num (by
        intro t ht
        obtain ⟨i,hi⟩ := near t ht
        exact ⟨i,i.property,hi⟩)
      simp only [he]
      exact ih l lt (hm.trans hlow) fit U y ne sp adm
    have e := h.finite (hc.trans hl.le) g hu hw ha step
    simp only [failures,he] at e
    exact e

theorem Atlas.unrestricted (h : Transfers cut μ) (hc : cut ≤ H) (hb : H ≤ b₀)
    (hn : N ≤ H) (h₀ : P.start N H b₀ μ) (h₁ : P.advances N H b₀ L)
    (hj : 2*H ≤ j) (hs : 128*2^j ≤ L+3)
    (hw : W₁.Nonempty) (ha : Flux.Spaced W₁ a₁ (1024*2^j)) : P.tail μ j W₁ a₁ :=
  Atlas.propagate h hc hb h₀ h₁ j (by omega) hs W₁ a₁ hw ha (admissible_root hj hw ha)

end Hubbard.Compass

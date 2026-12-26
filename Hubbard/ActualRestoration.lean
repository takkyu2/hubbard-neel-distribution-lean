module

public import Hubbard.InitialBoundary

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


def board (A : Stage) (O : ι → Site L) (i : ι) := arena (O i) A.D

def Watching (A : Stage) (O : ι → Site L) (μ : Measure (Space (Site L))) :=
  Watch.Family (lens A O) A.tiny A.short (cells (board A O)) μ A.x (Fintype.card ι) A.gap

theorem Watching.damaged [IsProbabilityMeasure μ] (h : Watching A O μ)
    {Q : ι → Finset (Site L)} (hs : ∀ i, Q i ⊆ board A O i) (hh : 1 ≤ b)
    (hx : tally Q ≤ Fintype.card ι * exp (b*A.x+A.gap)) :
    Limited μ (cells Q) A.x (Fintype.card ι)
      (2*(Fintype.card ι*exp (b*A.x-A.gap/2))) (A.damaged O) := by
  have hv := cells_mono hs
  have h₁ := Watch.Family.spoiled_bound h hv hh (by rw [cells_card];exact hx)
  have h₂ := (Watch.Family.exceptional_bound h).reduce hv
  have ht := (Watch.Family.gap h).huge.nn
  apply (h₁.pair h₂).mono
  rw [two_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub (le_mul_of_one_le_left ht hh) le_rfl)) (Nat.cast_nonneg _))

theorem Room.rare (h : Room A) (b k : ℝ) (hk : 0 ≤ k) :
    2*(k*exp (b*A.x-A.gap/2)) ≤ exp (b*A.x)*threshold A k/(128*major A.n) := by
  have hd : k*exp (-A.gap/8) ≤ threshold A k := mul_le_mul_of_nonneg_left h.room hk
  have hm : 0 < major A.n := exp_pos _
  have hv := rare_price (x:=A.x) (A:=b) hk hd
    (show 0 < 2*major A.n by positivity)
    (by linarith only [h.key] : 128*(2*major A.n) ≤ exp (A.gap/8))
    (show 0 ≤ A.gap by unfold Stage.gap;positivity)
  rw [le_div_iff₀ (by positivity)] at hv ⊢
  linarith only [hv]

theorem Watching.rare [IsProbabilityMeasure μ] (h : Watching A O μ)
    (hr : Room A) {Q : ι → Finset (Site L)} (hs : ∀ i, Q i ⊆ board A O i)
    (hh : 1 ≤ b) (hx : tally Q ≤ Fintype.card ι * exp (b*A.x+A.gap)) :
    Rare μ A.x (Fintype.card ι) (exp (b*A.x)*threshold A (Fintype.card ι)/(128*major A.n))
      Q (affected (A.damaged O)) :=
  rare_of_limited ((h.damaged hs hh hx).mono (hr.rare b _ (Nat.cast_nonneg _)))

theorem Watching.restored [IsProbabilityMeasure μ] (h : Watching A O μ)
    (hr : Room A) (hf : Funded A L B₁) (d₁ : Deck A B₁ O q) :
    Remains μ A.x (Fintype.card ι) (threshold A (Fintype.card ι))
      (rest (readout d₁) (island d₁) A.C (affected (A.damaged O)) (affected (A.exception O))) := by
  have g := hf.geom
  have hm (i) : domain d₁ i ⊆ board A O i := lot_in (d₁ i)
  have hh : 0 ≤ threshold A (Fintype.card ι) :=
    mul_nonneg (Nat.cast_nonneg _) ((exp_pos _).le.trans hr.room)
  have hp : exp A.x ≤ 2*(A.D:ℝ) := by rw [A.exp];linarith [Nat.cast_nonneg (α:=ℝ) A.D]
  apply remains_of_rare hf.clip g.large hh hp (hr.initial g d₁)
  · rw [sq,← exp_add,← two_mul]
    exact h.rare hr hm (by norm_num) ((domain_cap g d₁).trans
      (mul_le_mul_of_nonneg_left hr.spread (Nat.cast_nonneg _)))
  · have hs (i) : borders (readout d₁) (island d₁) i ⊆ board A O i :=
      (filter_subset ..).trans (hm i)
    have hb : A.lump ≤ exp (1*A.x+A.gap) := by
      rw [one_mul]
      exact g.lump.trans (A.exp.ge.trans (exp_le_exp.mpr
        (le_add_of_nonneg_right (Watch.Family.gap h).pos.le)))
    simpa only [one_mul] using h.rare hr hs le_rfl ((border_cap d₁).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
  have hz (i) : island d₁ i ⊆ board A O i := (kept_lot (d₁ i)).trans (hm i)
  have hb := hr.rare 1 (Fintype.card ι) (Nat.cast_nonneg _)
  rw [one_mul] at hb
  apply rare_of_limited
  exact ((Watch.Family.exceptional_bound h).reduce (cells_mono hz)).mono
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans hb)

end Hubbard.Compass

module

public import Hubbard.TorusReading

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
variable {P : Atlas} {v₀ w₂ d₂ : ℝ} {p₀ : ProbabilityMeasure Axis}

variable {s₀ : Sample} {chain : ℕ → Sample}


def macroRank (L : ℕ) := Nat.log 2 ((L+3)/128)

theorem macroRank_top : Tendsto macroRank atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^n*128)] with L hL
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))

theorem macroRank_lower (hl : 128 ≤ L+3) : 128*2^macroRank L ≤ L+3 :=
  (Nat.mul_le_mul_left 128 (Nat.pow_log_le_self 2 (by omega : (L+3)/128 ≠ 0))).trans
    (Nat.mul_div_le _ _)

theorem macroRank_upper (L : ℕ) : L+3 ≤ 256*2^macroRank L := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((L+3)/128)
  rw [Nat.div_lt_iff_lt_mul (by decide),pow_succ] at h
  unfold macroRank
  omega

theorem cost_linear : ∀ᶠ j : ℕ in atTop, 4*(j:ℝ) ≤ costAt j := by
  filter_upwards [poly_power 1 4 (show (1:ℝ) < 6/5 by norm_num)] with j hj
  have he := ratio_cost (j:=0) (k:=j) (by omega)
  rw [show costAt 0 = 1 by simp [costAt,powR,logEdge_eq],one_mul] at he
  rw [pow_one] at hj
  exact hj.trans he

theorem total_error : ∀ᶠ j : ℕ in atTop, ∀ L : ℕ, L+3 ≤ 256*2^j →
    XY.volume L * exp (-costAt j) ≤ exp (-(j:ℝ)) := by
  filter_upwards [cost_linear,eventually_ge_atTop 16] with j hj h
  intro L hL
  have hb : (16:ℝ) ≤ j := by exact_mod_cast h
  have hh : logEdge (j+8) ≤ (j:ℝ)+8 := by
    rw [logEdge_eq]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith only [log_two_lt_d9])
  have he : (L:ℝ)+3 ≤ exp (logEdge (j+8)) := by
    rw [exp_edge]
    exact_mod_cast (show L+3 ≤ 2^(j+8) by rw [pow_add,mul_comm];exact hL)
  rw [XY.volume_eq]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 2) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [hh,hj,hb]

end Hubbard.Compass

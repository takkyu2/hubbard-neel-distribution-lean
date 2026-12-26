module

public import Hubbard.SeedDirection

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


theorem poly_power (p : ℕ) (C : ℝ) (ha : 1 < x) :
    ∀ᶠ j : ℕ in atTop, C*(j:ℝ)^p ≤ x^j := by
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt p ha).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const (show (0:ℝ) < 1 by norm_num)] with j he
  have hx := zero_lt_one.trans ha
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at he
  exact he

theorem ratio_cost (h : 2*j ≤ k) : costAt j * (6/5:ℝ)^k ≤ costAt k := by
  have h₁ : 2*(j:ℝ) ≤ k := by exact_mod_cast h
  have h₂ := mul_le_mul_of_nonneg_right h₁ (log_pos (show (1:ℝ) < 2 by norm_num)).le
  have h₃ := mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith only [log_two_gt_d9])
    (Nat.cast_nonneg (α:=ℝ) k)
  have hf : 6/5 ≤ exp ((2:ℝ)/10) := by linarith only [add_one_le_exp ((2:ℝ)/10)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hf k) (show 0 ≤ costAt j from (exp_pos _).le)).trans
  rw [costAt,costAt,powR,powR,logEdge_eq,logEdge_eq,← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [h₂,h₃]

theorem rate_cost (j : ℕ) : costAt j ≤ Signal.rate (j+7) := by
  have he : exp (8/10*log 2) ≤ 193/100 := by
    have h : exp (8/10*log 2) * exp (2/10*log 2) = 2 := by
      rw [← exp_add,show 8/10*log 2+2/10*log 2=log 2 by ring,exp_log (by norm_num)]
    have hn : 11/10 ≤ exp (2/10*log 2) := by
      linarith only [log_two_gt_d9,add_one_le_exp (2/10*log 2)]
    linarith only [h,mul_le_mul_of_nonneg_left hn (exp_pos (8/10*log 2)).le]
  unfold Signal.rate costAt powR
  rw [logEdge_eq,mul_left_comm,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le he _).trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem frame_log (hk : 12 ≤ k) :
    0 ≤ log (frameSize k) ∧ log (frameSize k) ≤ 2*(k:ℝ) := by
  have h : 1 ≤ frameSize k := by unfold frameSize; omega
  have h₁ : 1 ≤ (frameSize k:ℝ) := by exact_mod_cast h
  refine ⟨log_nonneg h₁,?_⟩
  have h₂ : frameSize k ≤ 2^(k+12) := by
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [frameSize,pow_add,show (2:ℕ)^12=4096 by decide]
    omega
  apply (log_le_log (zero_lt_one.trans_le h₁) (Nat.cast_le (α:=ℝ) |>.mpr h₂)).trans
  rw [show log ((2^(k+12):ℕ):ℝ) = _ from logEdge_eq _]
  push_cast
  have ht : (12:ℝ) ≤ k := by exact_mod_cast hk
  exact (mul_le_of_le_one_right (by positivity) (by linarith only [log_two_lt_d9])).trans
    (by linarith only [ht])

end Hubbard.Compass

module

public import Hubbard.SeedExponents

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


theorem seed_discount : ∀ᶠ k : ℕ in atTop, ∀ j, 2*j ≤ k →
    Signal.cutoff * log (frameSize k)^2 ≤ (6/5:ℝ)^k * tolerance (j+7)^2 := by
  filter_upwards [eventually_ge_atTop 14,poly_power 2 (4*Signal.cutoff)
    (show (1:ℝ) < (6/5)*(99/100)^2 by norm_num)] with k hk he
  intro j hj
  obtain ⟨hl,hu⟩ := frame_log (k:=k) (by omega)
  have h : tolerance k ≤ tolerance (j+7) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) cutoff_pos.le).trans
  rw [show Signal.cutoff * (2*(k:ℝ))^2 = 4*Signal.cutoff*(k:ℝ)^2 by ring]
  apply he.trans
  rw [mul_pow,← pow_mul,mul_comm 2,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tolerance_pos k).le h 2) (by positivity)

theorem seed_numbers {f w : ℕ}
    (h : Signal.cutoff * log (frameSize k)^2 ≤ (6/5:ℝ)^k * tolerance (j+7)^2)
    (hj : 2*j ≤ k) (hn : f*costAt k ≤ w*costAt j) :
    Signal.cutoff * f * log (frameSize k)^2 ≤ w*tolerance (j+7)^2 := by
  have hc : 0 < costAt j := exp_pos _
  have he : (f:ℝ)*(6/5:ℝ)^k ≤ w := by
    apply le_of_mul_le_mul_right _ hc
    rw [mul_assoc,mul_comm _ (costAt j)]
    exact (mul_le_mul_of_nonneg_left (ratio_cost hj) (Nat.cast_nonneg _)).trans hn
  rw [mul_comm Signal.cutoff,mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem tendsto_half : Tendsto (fun j : ℕ => j/2) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*2)] with j hj using (Nat.le_div_iff_mul_le (by decide)).mpr hj

theorem half_ready : ∀ᶠ j : ℕ in atTop,
    480000000 ≤ ((2^(j/2):ℕ):ℝ)*tolerance (j/2)^2 := by
  have h := tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2*(99/100)^2 by norm_num)
  filter_upwards [(h.comp tendsto_half).eventually (eventually_ge_atTop 480000000)] with j hj
  simp only [Function.comp_apply] at hj
  rw [mul_pow,← pow_mul,mul_comm 2 (j/2),pow_mul] at hj
  push_cast
  exact hj

end Hubbard.Compass

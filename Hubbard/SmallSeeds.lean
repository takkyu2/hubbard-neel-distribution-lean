module

public import Hubbard.SeedThreshold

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


def startError (v w : ℝ) (j : ℕ) :=
  seedError j (j/2) (Signal.width (v^2) w (j/2))

theorem startError_le (v w : ℝ) (j : ℕ) :
    startError v w j ≤ (6+128^2*(8400/(w-v^2)))*tolerance (j/2) := by
  have h : (2:ℝ)^(j/2)/2^j ≤ tolerance (j/2) := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 ≤ 99/100) (j/2))
    rw [one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [startError,seedError,Signal.width,add_mul,mul_assoc,mul_div_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6)) _

theorem startError_small (v w : ℝ) (hw : v^2 < w) (p : ℕ) (ha : 0 < x) :
    ∀ᶠ j : ℕ in atTop, startError v w j*(j:ℝ)^p ≤ x := by
  let C := 6+128^2*(8400/(w-v^2))
  have hm : 0 < C := by have := sub_pos.mpr hw;unfold C;positivity
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one p
    (by norm_num : 0 ≤ (99:ℝ)/100) (by norm_num)).comp tendsto_half).const_mul (C*3^p)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const ha,eventually_ge_atTop 2] with j hj h₂
  have he : (j:ℝ) ≤ 3*↑(j/2:ℕ) := by exact_mod_cast (show j ≤ 3*(j/2) by omega)
  apply (mul_le_mul (startError_le v w j) (pow_le_pow_left₀ (by positivity) he p)
    (by positivity) (mul_nonneg hm.le (tolerance_pos _).le)).trans
  apply le_trans _ hj
  simp only [Function.comp_apply,tolerance,C]
  exact le_of_eq (by ring)

def startSize (v w b : ℝ) (j : ℕ) : Prop :=
  b + 2*startError v w j ≤ v ∧ 6/v * startError v w j ≤ 1/(j:ℝ)^120

theorem startSize_at (hv : 0 < v₀) (hw : v₀^2 < w₂) (hb : b < v₀) :
    ∀ᶠ j : ℕ in atTop, startSize v₀ w₂ b j := by
  filter_upwards [startError_small v₀ w₂ hw 0 (show 0 < (v₀-b)/2 by linarith),
    startError_small v₀ w₂ hw 120 (show 0 < v₀/6 by positivity),eventually_ge_atTop 1]
    with j h₀ h₁ hj
  rw [pow_zero,mul_one] at h₀
  have hpos : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  refine ⟨by linarith only [h₀],?_⟩
  rw [le_div_iff₀ (by positivity),mul_assoc,div_mul_eq_mul_div,div_le_iff₀ hv,one_mul]
  linarith only [h₁]

def SimpleSeeds (P : Atlas) (b : ℝ) (N H : ℕ) :=
  ∀ j, N ≤ j → j ≤ H → (P.strict j).seed = true ∧
    (P.strict j).base ≤ b ∧ 1/(j:ℝ)^120 ≤ (P.strict j).diam

theorem seed_fails (hh : startSize v₀ w₂ b j) (hs : SimpleSeeds P b N H)
    (hj : N ≤ j) (hj' : j ≤ H) (hv : 0 < v₀) (hl : 2*2^(j+7) ≤ L+3) :
    joint W₁ (fun t => P.loss j (a₁ t)) ⊆
      Signal.failures W₁ (fun t => seedCorner j (a₁ t)) (j+7) (j/2) (v₀^2)
        (Signal.width (v₀^2) w₂ (j/2)) := by
  obtain ⟨he,hb,hd⟩ := hs j hj hj'
  intro R hf t ht hg
  exact failure_subset _ _ _ (Set.mem_iInter₂.mp hf t ht)
    (steady_good hg (by omega) hl hv he
      ((add_le_add_left hb _).trans hh.1) (hh.2.trans hd))

end Hubbard.Compass

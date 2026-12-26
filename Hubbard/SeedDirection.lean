module

public import Hubbard.SeedFrames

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


theorem sample_components {o y : Site L} (hj : j ≤ L+3) (hs : s ≤ L+3)
    (he : ∀ i : Fin 3, |Signal.block y j (Signal.spin R i) -
      Signal.block o s (Signal.spin R i)| ≤ ε) :
    ‖sample R j y - sample R s o‖ ≤ ε := by
  simp only [Signal.spin,← sample_axis R y hj,← sample_axis R o hs] at he
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,Prod.fst_sub,Prod.snd_sub]
  simpa [Signal.coord,dot] using And.intro (he 0) (And.intro (he 1) (he 2))

def seedError (j k : ℕ) (η : ℝ) : ℝ :=
  6*(2:ℝ)^k/2^j+128^2*η

theorem steady_sample (h : Steady (2^(j+7)) (2^k) v₀ η (seedCorner j o) R)
    (hk : k ≤ j) (hl : 2*2^(j+7) ≤ L+3) (hy : Flux.Near (8*2^j) o y₀) :
    ‖sample R (2^j) y₀ - sample R (2*2^(j+7)) (seedCorner j o)‖ ≤ seedError j k η := by
  have hr : 2^j ≤ (2^(j+7):ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
  apply sample_components (by omega) hl
  intro i
  have hM : 1/((↑(2^j:ℕ):ℝ)^2) ≤ 128^2/((↑(2^(j+7):ℕ):ℝ)^2) := by
    rw [seed_side]
    push_cast
    rw [mul_pow]
    field_simp
    exact le_rfl
  apply (h.box (by norm_num) (by omega) y₀ (by positivity)
    (Nat.pow_le_pow_right (by decide) hk) hr (seed_contains hy) hM le_rfl i).trans_eq
  unfold seedError
  push_cast
  ring

theorem steady_good (h : Steady (2^(j+7)) (2^k) (v₀^2) η (seedCorner j o) R)
    (hk : k ≤ j) (hl : 2*2^(j+7) ≤ L+3) (hv : 0 < v₀)
    (hs : T.seed = true) (hb : T.base + 2*seedError j k η ≤ v₀)
    (hd : 6/v₀*seedError j k η ≤ T.diam) :
    Good T F₀ C b R (2^j) o := by
  let w := sample R (2*2^(j+7)) (seedCorner j o)
  have hw : v₀ ≤ mag w := by
    apply le_of_sq_le_sq _ (mag_nn w)
    rw [show mag w ^ 2 = _ from sample_sq _ _ hl]
    exact h.1
  have hr (y) (hy : Flux.Near (8*2^j) o y) :
      ‖point R (2^j) y - dir w‖ ≤ 3/v₀*seedError j k η := by
    rw [norm_sub_rev]
    exact (dir_lip hv hw _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_rev ..).le.trans (steady_sample h hk hl hy)) (by positivity))
  refine ⟨?_,?_,fun hf => by simp [hs] at hf⟩
  · intro y hy
    have ht : ‖sample R (2^j) y-w‖ ≤ seedError j k η := steady_sample h hk hl hy
    linarith only [hb,hw,ht,(abs_le.mp (mag_lip (sample R (2^j) y) w)).1]
  intro y hy z hz
  exact (ball_pair (hr y hy) (hr z hz)).trans ((le_of_eq (by ring)).trans hd)

end Hubbard.Compass

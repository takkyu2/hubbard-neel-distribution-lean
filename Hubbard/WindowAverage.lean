module

public import Hubbard.SeedLaunch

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


theorem mean_all_windows (hs : 0 < s) (hl : s ≤ L+3) (F : Site L → E) :
    mean univ (fun o => mean (points o s) F) = mean univ F := by
  have h : (Signal.grid s).Nonempty := card_pos.mp (by rw [grid_size];positivity)
  have e (p : Signal.Index) : mean univ (fun o => F (walk o p)) = mean univ F :=
    congrArg ((↑(univ : Finset (Site L)).card:ℝ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.addRight ((p.1:Coord L),(p.2:Coord L))) F)
  simp_rw [square_mean _ hl]
  rw [mean_comm]
  simp_rw [e]
  exact mean_const h _

theorem full_mean (R : Space (Site L)) :
    full R = mag (mean univ fun i => measured (R i))^2 := by
  rw [mag_sq]
  simp [full,radiusSq,projection,mean,dot,measured,Prod.fst_sum,Prod.snd_sum,← mul_sum,sq]

theorem full_windows (R : Space (Site L)) (hs : 0 < s) (hl : s ≤ L+3) :
    full R = mag (mean univ (sample R s))^2 := by
  rw [full_mean]
  unfold sample
  rw [mean_all_windows hs hl]

omit [Fintype ι] in
theorem aligned_mean (hi : I.Nonempty) (hu : Direction u) (hl : 0 ≤ b)
    (hc : 0 ≤ d) (ha : ∀ i ∈ I, b ≤ mag (f i))
    (hb : ∀ i ∈ I, mag (f i) ≤ 3) (hd : ∀ i ∈ I, ‖dir (f i)-u‖ ≤ d) :
    b-6*d ≤ mag (mean I f) := by
  have hn := mean_lower hi ha
  have hj := mean_upper hi hb
  have he := blend_close (fun i (_ : i ∈ I) => mag_nn (f i)) hd
  simp only [blend,mag_dir] at he
  linarith only [hn,mag_from hu (hl.trans hn) he,mul_le_mul_of_nonneg_right hj hc]

theorem all_origins (o : Site L) : points o (L+3) = univ := by
  apply Finset.eq_univ_of_card
  rw [nodes_card _ le_rfl]
  have he := XY.volume_eq L
  unfold XY.volume at he
  exact_mod_cast he.symm

end Hubbard.Compass

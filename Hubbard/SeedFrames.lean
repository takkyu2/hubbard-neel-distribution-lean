module

public import Hubbard.AllRanks
public import Hubbard.Initialization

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


def frameSize (j : ℕ) := 2048*2^j+1
def seedCorner (j : ℕ) (o : Site L) := retreat o (32*2^j)

theorem seed_side (j : ℕ) : 2^(j+7) = 128*(2^j:ℕ) := by
  rw [pow_add,mul_comm]
  rfl

theorem seedCorner_near (o : Site L) (j : ℕ) : Flux.Near (32*2^j) o (seedCorner j o) := by
  have t := Flux.near_shift (s:=32*2^j) (v:=(32*2^j,32*2^j)) (seedCorner j o)
    (in_grid.mpr (by simp))
  rw [seedCorner,retreat_corner] at t
  exact t.symm

theorem seed_contains (hy : Flux.Near (8*2^j) o y₀) :
    points y₀ (2^j) ⊆ points (seedCorner j o) (2^(j+7)) := by
  have hp : 0 < (2:ℕ)^j := by positivity
  apply (points_nest (k:=2^j) (t:=32*2^j) hy (by omega)).trans
  unfold hood seedCorner
  rw [seed_side]
  exact Signal.points_mono _ (by omega)

theorem seed_near (o : Site L) (j : ℕ) :
    points (seedCorner j o) (2*2^(j+7)) ⊆ hood o (1024*2^j) := by
  rw [seed_side]
  exact points_nest (seedCorner_near o j) (by omega)

omit [Fintype ι] in
theorem seed_blocks (hr : j ≤ k) (hs : Flux.Spaced I₀ O (1024*2^k))
    (hw : Flux.Spaced W₁ a₁ (1024*2^j))
    (hn : ∀ t ∈ W₁, ∃ i ∈ I₀, Flux.Near (128*(2^k-2^j)) (O i) (a₁ t)) :
    Blocks I₀ (frameSize k) (fun i => retreat (O i) (1024*2^k)) W₁
      (fun t => seedCorner j (a₁ t)) (2^(j+7)) := by
  have h : (2:ℕ)^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hr
  have hsize : frameSize k = 2*(1024*2^k)+1 := by unfold frameSize;omega
  rw [hsize]
  refine ⟨hs,hw.inside (fun i _ => seed_near _ j),?_,Nat.succ_le_of_lt (by positivity),by rw [seed_side];omega⟩
  intro t ht
  obtain ⟨i,hi,he⟩ := hn t ht
  exact ⟨i,hi,(seed_near _ j).trans (hood_nest he (by omega))⟩

end Hubbard.Compass

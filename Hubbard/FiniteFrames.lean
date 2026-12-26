module

public import Hubbard.DenseDetection

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave LocalTurn.Tile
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


theorem compact_directions : IsCompact {u : Vector | Direction u} := by
  refine (isCompact_closedBall (0:Vector) 1).of_isClosed_subset ?_ ?_
  · unfold Direction
    exact isClosed_eq (by fun_prop) continuous_const
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_unit hu

/-- The same finite list serves at every stage and for all ground states. -/
def Ample (F : Finset Plane) (h : ℝ) : Prop :=
  ∀ u : Vector, Direction u → ∃ p ∈ F, ‖u-p.a‖ ≤ h/4096

theorem finite_planes (hh : 0 < h) : ∃ F : Finset Plane, Ample F h := by
  obtain ⟨F,hF⟩ := compact_directions.elim_finite_subcover
    (fun p : Plane => Metric.ball p.a (h/4096)) (fun _ => Metric.isOpen_ball) (by
      intro u hu
      obtain ⟨p,hp⟩ := Plane.exists_axis hu
      exact Set.mem_iUnion.mpr ⟨p,Metric.mem_ball.mpr (by rw [hp,dist_self];positivity)⟩)
  refine ⟨F,fun u hu => ?_⟩
  obtain ⟨p,hp,hb⟩ := Set.mem_iUnion₂.mp (hF hu)
  exact ⟨p,hp,by rw [← dist_eq_norm];exact (Metric.mem_ball.mp hb).le⟩

theorem Ample.live (hF : Ample F₀ h) : F₀.Nonempty := by
  obtain ⟨p,hp,_⟩ := hF (1,0,0) (by norm_num [Direction])
  exact ⟨p,hp⟩

end Hubbard.Compass

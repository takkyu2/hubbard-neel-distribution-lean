module

public import Hubbard.ChildPartition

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


/-- Add a prescribed root direction without assuming that the image of
the hard rule is closed. A zero unmodified detector is sufficient. -/
def pinned (T : Rule) (F₀ : Finset Plane) (C h δ : ℝ) (s : ℕ) (o : Site L)
    (P : Space (Site L) → Prop) (R : Space (Site L)) :=
  R ∉ bad T F₀ C h δ s o ∧ P R

variable {P₁ : Space (Site L) → Prop}

theorem Cushion.good (hb : Cushion T h m δ ε)
    (hn : R ∉ bad T F₀ C h δ s o) :
    Good (T.relax ε) F₀ C (h/2) R s o :=
  hb.usable (lt_of_le_of_lt (le_of_not_gt hn) (by norm_num : (0:ℝ) < 3/4))

theorem Cushion.pinned_good (hb : Cushion T h m δ ε)
    (h₁ : alarm F₀ C (δ/2) T.mesh s o (pinned T F₀ C h δ s o P₁) R < 3/4) :
    Good (T.relax ε) F₀ C (h/2) R s o ∧
    ∃ r, Good (T.relax ε) F₀ C (h/2) r s o ∧ P₁ r ∧ Perturb F₀ C T.mesh s o R r (δ/2) := by
  have hd := hb.scale
  obtain ⟨r,⟨hn,hp⟩,he⟩ := detector_buffer (half_pos hd) h₁
  refine ⟨hb.usable ?_,r,hb.good hn,hp,perturb (half_pos hd).le he⟩
  have ha := (abs_le.mp (detector_lip hd he (tests T F₀ C h s o))).2
  have hz : detector (fields F₀ C T.mesh s o) (tests T F₀ C h s o) δ r ≤ 0 :=
    le_of_not_gt hn
  have hh : δ/2/δ = 1/2 := by field_simp
  unfold alarm
  linarith only [ha,hz,hh]

/-- Local bounds at all child scales. -/
structure Calibrated (A : Stage) (L : ℕ) : Prop where
  geom : Geometry A L
  ample : Ample A.F A.h
  nonneg : 0 ≤ A.C
  cushion : ∀ j, A.bottom ≤ j → j ≤ A.top →
    Cushion (A.strict j) A.gate A.c (A.width j) (A.slack j)
  large : ∀ j, A.bottom ≤ j → j ≤ A.top → Large (A.strict j).mesh
  fit : ∀ j, A.bottom ≤ j → j ≤ A.top → side (A.strict j).mesh ≤ 2^j
  anchor : 3/A.c*(A.width A.top/2) ≤ A.h/4096

theorem Stage.half_gate (A : Stage) : A.gate/2 = A.radius := by
  rw [gate,radius];ring

theorem Calibrated.good (g : Calibrated A L) (hl : A.bottom ≤ j) (hh : j ≤ A.top)
    (hn : R ∉ A.loss j o) : Good (A.child j) A.F A.C A.radius R (2^j) o := by
  rw [← A.half_gate]
  exact (g.cushion j hl hh).good hn

theorem Calibrated.alarm (g : Calibrated A L) (hl : A.bottom ≤ j) (hh : j ≤ A.top)
    (o : Site L) (P : Space (Site L) → Prop) :
    Alarm A.F A.C (A.width j) (A.strict j).mesh (2^j) o P :=
  alarm_of _ g.nonneg (g.cushion j hl hh).scale (g.large j hl hh) (g.fit j hl hh)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans g.geom.child.le)).trans g.geom.width) _ _

theorem Calibrated.meas (g : Calibrated A L) (hl : A.bottom ≤ j) (hh : j ≤ A.top)
    (o : Site L) : MeasurableSet (A.loss j o) := (g.alarm hl hh o _).meas

end Hubbard.Compass

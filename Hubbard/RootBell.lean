module

public import Hubbard.FixedMask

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


def lost (A : Stage) (o : Site L) (sh : Label) :=
  A.loss sh.1 (corner A o sh)

def aligns (A : Stage) (o z : Site L) (p : Plane) (sh : Label) (R : Space (Site L)) :=
  sh.1 = A.top → z ∈ tile A o sh → ‖point R (2^A.top) z - p.a‖ ≤ A.h/4096

def bell (A : Stage) (o z : Site L) (p : Plane) (sh : Label) :=
  alarm A.F A.C (A.width sh.1/2) (A.strict sh.1).mesh (edge sh) (corner A o sh)
    (pinned (A.strict sh.1) A.F A.C A.gate (A.width sh.1) (edge sh) (corner A o sh)
      (aligns A o z p sh))

theorem bell_off (h : R ∉ lost A o sh) (hz : aligns A o z₀ p sh R) :
    bell A o z₀ p sh R = 0 :=
  detector_success ⟨h,hz⟩ _ _

theorem Calibrated.read (g : Calibrated A L) (hl : A.bottom ≤ sh.1) (hh : sh.1 ≤ A.top)
    (h₁ : bell A o z₀ p sh R < 3/4) :
    Good (A.child sh.1) A.F A.C A.radius R (edge sh) (corner A o sh) ∧
    (sh.1 = A.top → z₀ ∈ tile A o sh → ‖point R (2^A.top) z₀-p.a‖ ≤ A.radius/64) := by

  have hb := g.cushion _ hl hh
  obtain ⟨hu,r,hv,hp,he⟩ := hb.pinned_good h₁
  refine ⟨by rw [← A.half_gate];exact hu,?_⟩
  intro ht hz
  have hn := (near_points hz).mono (show edge sh ≤ 8*edge sh by omega)
  have hm := hb.length.trans (hv.long _ hn)
  have hd := he.point hn hb.pos hm
  rw [edge,ht] at hd
  have hx := g.anchor
  exact (two_norm hd (hp ht hz)).trans (by rw [Stage.radius];linarith only [hx])

theorem Calibrated.at_cell (g : Calibrated A L) (hl : A.bottom ≤ j) (hh : j ≤ A.top)
    (hs : sh ∈ sheet A j) (ho : y₀ ∈ tile A o sh) (hn : R ∉ lost A o sh) :
    A.cloud R j y₀ := by
  obtain ⟨rfl,_⟩ := in_sheet.mp hs
  exact ⟨_,near_points ho,g.good hl hh hn⟩

theorem sheet_book (hl : k ≤ j) (hh : j ≤ l) (ht : sh ∈ sheet A j) :
    sh ∈ book A k l := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hl,hh⟩,ht⟩

theorem Calibrated.bell_law (g : Calibrated A L) (hl : A.bottom ≤ sh.1)
    (hh : sh.1 ≤ A.top) (o z : Site L) (p : Plane) :
    Alarm A.F A.C (A.width sh.1/2) (A.strict sh.1).mesh (edge sh) (corner A o sh)
      (pinned (A.strict sh.1) A.F A.C A.gate (A.width sh.1) (edge sh) (corner A o sh)
        (aligns A o z p sh)) :=
  ⟨half_pos (g.cushion _ hl hh).scale,(g.alarm hl hh _ (fun _ => True)).reads⟩

end Hubbard.Compass

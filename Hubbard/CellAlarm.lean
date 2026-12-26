module

public import Hubbard.CellRule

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
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C A : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}

open Flux

variable {T U V : Rule} {he : Even (L+3)}



/-- A recipe for a cell test. It may optionally prescribe an
additional constraint on the distinguished cell. -/
def alarm (F₀ : Finset Plane) (C δ : ℝ) (n s : ℕ) (o : Site L) (P : Space (Site L) → Prop) :=
  detector (fields F₀ C n s o) P δ

structure Alarm (F₀ : Finset Plane) (C δ : ℝ) (n s : ℕ) (o : Site L)
    (P : Space (Site L) → Prop) : Prop where
  positive : 0 < δ
  reads : Sensor (hood o (10*s)) (modulus C n s) (fields F₀ C n s o)

variable {P : Space (Site L) → Prop}

theorem alarm_of (F₀ : Finset Plane) (hC : 0 ≤ C) (hd : 0 < δ)
    (hn : Large n) (hs : side n ≤ s) (hL : s ≤ L+3)
    (o : Site L) (P : Space (Site L) → Prop) : Alarm F₀ C δ n s o P :=
  ⟨hd,fields_sensor F₀ hC o hn hs hL⟩

theorem Alarm.cont (H : Alarm F₀ C δ n s o P) :
    Continuous (alarm F₀ C δ n s o P) := detector_cont H.reads.cont _ _

theorem Alarm.nn (H : Alarm F₀ C δ n s o P) (R : Space (Site L)) :
    0 ≤ alarm F₀ C δ n s o P R := detector_nn H.positive.le _ _ _

theorem Alarm.slope (H : Alarm F₀ C δ n s o P) (he : Even (L+3)) :
    Slope (squareBox he) (Halo.grow (hood o (10*s)) 1) (alarm F₀ C δ n s o P)
      (2*(modulus C n s/δ)) :=
  SiteBound.slope he (H.reads.cost H.positive _) (detector_dep H.reads.dep _ _)

theorem Alarm.buffer (H : Alarm F₀ C δ n s o P)
    (h : alarm F₀ C δ n s o P R < 3/4) :
    ∃ r, P r ∧ Perturb F₀ C n s o R r δ := by
  obtain ⟨r,hr,he⟩ := detector_buffer H.positive h
  exact ⟨r,hr,perturb H.positive.le he⟩



def tests (T : Rule) (F₀ : Finset Plane) (C h : ℝ) (s : ℕ) (o : Site L)
    (R : Space (Site L)) := Good T F₀ C h R s o

def fixes (T : Rule) (F₀ : Finset Plane) (C h : ℝ) (s : ℕ) (o : Site L)
    (p : Plane) (η : ℝ) (R : Space (Site L)) :=
  Good T F₀ C h R s o ∧ ‖point R s o-p.a‖ ≤ η

theorem Cushion.usable (hb : Cushion T h m δ ε)
    (h₁ : alarm F₀ C δ T.mesh s o (tests T F₀ C h s o) R < 3/4) :
    Good (T.relax ε) F₀ C (h/2) R s o := by
  obtain ⟨r,hr,he⟩ := detector_buffer hb.scale h₁
  exact Good.buffer hr (perturb hb.scale.le he) hb

theorem Cushion.anchor (hb : Cushion T h m δ ε)
    (h₁ : alarm F₀ C δ T.mesh s o (fixes T F₀ C h s o p η) R < 3/4) :
    Good (T.relax ε) F₀ C (h/2) R s o ∧ ‖point R s o-p.a‖ ≤ 3/m*δ+η := by
  obtain ⟨r,⟨hr,hp⟩,he⟩ := detector_buffer hb.scale h₁
  have hm := hb.pos
  have hd := hb.scale
  have hh := Flux.Near.refl o (8*s)
  have hv : m ≤ mag (sample r s o) := by
    linarith only [hr.long o hh,hb.length,hb.margin,hd,show 0 ≤ 3/m*δ by positivity]
  exact ⟨hr.buffer (perturb hd.le he) hb,two_norm ((perturb hd.le he).point hh hm hv) hp⟩



def bad (T : Rule) (F₀ : Finset Plane) (C h δ : ℝ) (s : ℕ) (o : Site L) :=
  failure (fields F₀ C T.mesh s o) (tests T F₀ C h s o) δ

theorem Good.no_bad (H : Good T F₀ C h R s o) (δ : ℝ) :
    R ∉ bad T F₀ C h δ s o := fun hr => failure_subset _ _ _ hr H

theorem Alarm.clean (H : Alarm F₀ C δ T.mesh s o (tests T F₀ C h s o))
    (hr : R ∉ bad T F₀ C h δ s o) :
    alarm F₀ C δ T.mesh s o (tests T F₀ C h s o) R = 0 :=
  le_antisymm (le_of_not_gt hr) (H.nn R)

theorem Alarm.meas (H : Alarm F₀ C δ T.mesh s o (tests T F₀ C h s o)) :
    MeasurableSet (bad T F₀ C h δ s o) :=
  failure_meas H.reads.cont _ _


end Hubbard.Compass

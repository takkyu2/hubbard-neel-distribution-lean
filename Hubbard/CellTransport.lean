module

public import Hubbard.TransportLink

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

variable {W : Rule} {z₁ : Site L}



/-- At seed scales the measured direction itself supplies the
coordinate. Longer scales use the average of the clipped primitives. -/
def mark (T : Rule) (p : Plane) (C : ℝ) (R : Space (Site L)) (s : ℕ) (y : Site L) : Mark :=
  ⟨point R s y,if T.seed then lift p (point R s y) else coarse p C R (2*T.mesh) s y⟩

def fee (T : Rule) := if T.seed then 6*T.diam else T.osc

def errorAt (T : Rule) := if T.seed then (0:ℝ) else T.tol

def toll (T U : Rule) := if T.seed then errorAt U else 0

structure Sound (T : Rule) (h : ℝ) : Prop where
  pos : 0 < T.base
  spread : 0 ≤ T.diam
  small : 3*T.diam ≤ h/2
  narrow : h ≤ 1/510
  loose : 0 ≤ T.tol
  precise : T.tol ≤ h/16
  drift : 0 ≤ T.osc

theorem Sound.nn (ht : Sound T h) : 0 ≤ h := by linarith only [ht.spread,ht.small]

theorem Sound.fee (ht : Sound T h) : 0 ≤ Compass.fee T := by
  unfold Compass.fee
  split
  · linarith only [ht.spread]
  exact ht.drift

theorem Sound.err (ht : Sound T h) : 0 ≤ errorAt T ∧ errorAt T ≤ h/16 := by
  unfold errorAt
  split
  · exact ⟨le_rfl,by linarith only [ht.nn]⟩
  exact ⟨ht.loose,ht.precise⟩

theorem Sound.toll (ht : Sound U h) (T : Rule) : 0 ≤ Compass.toll T U := by
  unfold Compass.toll
  split
  · exact ht.err.1
  exact le_rfl



theorem Good.error (g : Good T F₀ C h R s o) (hp : p ∈ F₀)
    (hy : Flux.Near (8*s) o y₀) (ha : ‖point R s y₀-p.a‖ ≤ h) :
    ‖lift p (point R s y₀)-(mark T p C R s y₀).value‖ ≤ errorAt T := by
  cases he : T.seed
  · simpa only [mark,he,errorAt,Bool.false_eq_true,ite_false] using
      (g.charts he p hp y₀ hy ha).approx _ hy
  simp [mark,errorAt,he]

theorem Good.stable (g : Good T F₀ C h R s o) (ht : Sound T h)
    (hp : p ∈ F₀) (hy : Flux.Near (8*s) o y₀) :
    Stable p h (mark T p C R s y₀) :=
  ⟨g.unit ht.pos hy,fun ha => (g.error hp hy ha).trans ht.err.2⟩

theorem Good.across (g : Good T F₀ C h R s o) (ht : Sound T h) (hp : p ∈ F₀)
    (hy : Flux.Near (8*s) o y₀) (hz : Flux.Near (8*s) o z₀) :
    Link p h (mark T p C R s y₀) (mark T p C R s z₀) (fee T) := by
  have hd := g.diam _ hy _ hz
  have hn := (norm_nonneg _).trans hd
  refine local_link ht.narrow (g.stable ht hp hy) (g.stable ht hp hz)
    (hd.trans (by linarith only [ht.small,hn])) ht.fee ?_
  intro ha hb
  cases he : T.seed
  · simpa only [mark,fee,he,Bool.false_eq_true,ite_false] using
      (g.charts he p hp y₀ hy ha).osc _ hy _ hz
  simp only [mark,fee,he,ite_true]
  exact (lift_lip (p:=p) ht.narrow (g.unit ht.pos hy) (g.unit ht.pos hz) ha hb).trans
    (by linarith only [hd,hn])



theorem Good.up (g : Good T F₀ C h R s o) (g' : Good U F₀ C h R (2*s) z₀)
    (ht : Sound T h) (hu : Sound U h) (hp : p ∈ F₀) (hm : Matches T U)
    (hr : T.seed = false → U.seed = false) (hy : Flux.Near (7*s) o y₀)
    (hz : Flux.Near (8*(2*s)) z₀ y₀) (hs : 0 < s) (hL : 2*s ≤ L+3) :
    Link p h (mark T p C R s y₀) (mark U p C R (2*s) y₀) (fee T+fee U+toll T U) := by
  have hx := hy.mono (by omega : 7*s ≤ 8*s)
  have hd : ‖point R s y₀-point R (2*s) y₀‖ ≤ 3*T.diam :=
    (norm_sub_rev ..).le.trans (g.step ht.pos hy hs hL)
  refine local_link ht.narrow (g.stable ht hp hx) (g'.stable hu hp hz) (hd.trans ht.small)
    (add_nonneg (add_nonneg ht.fee hu.fee) (hu.toll T)) ?_
  intro ha hb
  cases he : T.seed
  · have h₀ := (g.charts he p hp _ hx ha).crossing
      (g'.charts (hr he) p hp _ hz hb) hm hy hz hs hL hu.drift
    rw [norm_sub_rev,add_comm] at h₀
    simpa only [mark,fee,toll,he,hr he,Bool.false_eq_true,ite_false,add_zero] using h₀
  have h₀ := lift_lip (p:=p) ht.narrow (g.unit ht.pos hx) (g'.unit hu.pos hz) ha hb
  have h₁ := two_norm h₀ (g'.error hp hz hb)
  simp only [mark,fee,toll,he,ite_true] at *
  linarith only [h₁,hd,show 0 ≤ (if U.seed then 6*U.diam else U.osc) from hu.fee]


end Hubbard.Compass

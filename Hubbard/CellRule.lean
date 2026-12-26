module

public import Hubbard.WindowSensor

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



structure Rule where
  mesh : ℕ
  seed : Bool
  base : ℝ
  diam : ℝ
  tol : ℝ
  osc : ℝ

def Rule.relax (T : Rule) (ε : ℝ) : Rule :=
  {T with base := T.base-ε, diam := T.diam+ε, tol := T.tol+ε, osc := T.osc+ε}

def point (R : Space (Site L)) (s : ℕ) (o : Site L) := dir (sample R s o)

variable {T : Rule}

structure Works (T : Rule) (p : Plane) (C : ℝ) (R : Space (Site L)) (s : ℕ) (o : Site L) :
    Prop where
  approx : ∀ y, Flux.Near (8*s) o y →
    ‖lift p (point R s y) - coarse p C R (2*T.mesh) s y‖ ≤ T.tol
  osc : ∀ y, Flux.Near (8*s) o y → ∀ z, Flux.Near (8*s) o z →
    ‖coarse p C R (2*T.mesh) s y - coarse p C R (2*T.mesh) s z‖ ≤ T.osc
  switch : ∀ y, Flux.Near (8*s) o y →
    ‖coarse p C R (2*T.mesh) s y - coarse p C R T.mesh s y‖ ≤ T.osc

/-- Hard requirement at one cell. A seed only needs length and diameter. -/
structure Good (T : Rule) (F₀ : Finset Plane) (C h : ℝ) (R : Space (Site L))
    (s : ℕ) (o : Site L) : Prop where
  long : ∀ y, Flux.Near (8*s) o y → T.base ≤ mag (sample R s y)
  diam : ∀ y, Flux.Near (8*s) o y → ∀ z, Flux.Near (8*s) o z →
    ‖point R s y-point R s z‖ ≤ T.diam
  charts : T.seed = false → ∀ p ∈ F₀, ∀ y, Flux.Near (8*s) o y →
    ‖point R s y-p.a‖ ≤ h → Works T p C R s o



theorem Perturb.point (g : Perturb F₀ C n s o R R' δ) (hy : Flux.Near (8*s) o y₀)
    (hm : 0 < m) (hl : m ≤ mag (sample R' s y₀)) :
    ‖Compass.point R s y₀-Compass.point R' s y₀‖ ≤ 3/m*δ := by
  rw [norm_sub_rev]
  apply (dir_lip hm hl (sample R s y₀)).trans
  exact mul_le_mul_of_nonneg_left ((norm_sub_rev ..).le.trans (g.raw _ hy)) (by positivity)

theorem Perturb.first (g : Perturb F₀ C n s o R R' δ) (hp : p ∈ F₀)
    (hy : Flux.Near (8*s) o y₀) :
    ‖coarse p C R (2*n) s y₀ - coarse p C R' (2*n) s y₀‖ ≤ δ :=
  g.phase p hp true y₀ hy

theorem Perturb.second (g : Perturb F₀ C n s o R R' δ) (hp : p ∈ F₀)
    (hy : Flux.Near (8*s) o y₀) :
    ‖coarse p C R n s y₀ - coarse p C R' n s y₀‖ ≤ δ :=
  g.phase p hp false y₀ hy

theorem perturb_pair (hu : ‖u-v‖ ≤ ε) (hv : ‖v-w‖ ≤ d) (hw : ‖a-w‖ ≤ δ) :
    ‖u-a‖ ≤ ε+d+δ := ball_pair (two_norm hu hv) hw



structure Cushion (T : Rule) (h m δ ε : ℝ) : Prop where
  pos : 0 < m
  length : m ≤ T.base-ε
  scale : 0 < δ
  margin : 2*(3/m*δ)+2*δ ≤ ε
  angle : 3/m*δ ≤ h/2
  narrow : h+T.diam+3/m*δ ≤ 1/510

theorem Good.buffer (H : Good T F₀ C h R' s o) (g : Perturb F₀ C T.mesh s o R R' δ)
    (hb : Cushion T h m δ ε) : Good (T.relax ε) F₀ C (h/2) R s o := by
  have hm := hb.pos
  have hd := hb.scale
  have hd' : 0 ≤ 3/m*δ := by positivity
  have hl (y) (hy : Flux.Near (8*s) o y) : T.base-ε ≤ mag (sample R s y) := by
    linarith only [(abs_le.mp (mag_lip (sample R s y) (sample R' s y))).1,g.raw _ hy,
      H.long _ hy,hb.margin,hd']
  have hv (y) (hy : Flux.Near (8*s) o y) : m ≤ mag (sample R' s y) := by
    linarith only [hb.length,H.long _ hy,hb.margin,hd',hd]
  have hx (y) (hy : Flux.Near (8*s) o y) := g.point hy hm (hv y hy)
  refine ⟨hl,?_,?_⟩
  · intro y hy z hz
    exact (perturb_pair (hx y hy) (H.diam y hy z hz) (hx z hz)).trans
      (show _ ≤ T.diam+ε by linarith only [hb.margin,hd])
  intro hreg p hp y hy ha
  have h₁ : ‖point R' s y-p.a‖ ≤ h :=
    (two_norm ((norm_sub_rev ..).le.trans (hx _ hy)) ha).trans (by linarith only [hb.angle])
  have hw := H.charts hreg p hp y hy h₁
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have h₂ := two_norm (H.diam z hz y hy) h₁
    have h₃ := two_norm (hx _ hz) h₂
    have ht := lift_lip (p:=p) (le_refl ((1:ℝ)/510))
      (dir_unit (hm.trans_le (hb.length.trans (hl _ hz)))) (dir_unit (hm.trans_le (hv _ hz)))
      (h₃.trans (by linarith only [hb.narrow])) (h₂.trans (by linarith only [hb.narrow,hd']))
    change _ ≤ 2*‖point R s z-point R' s z‖ at ht
    exact (perturb_pair ht (hw.approx _ hz) (g.first hp hz)).trans
      (show _ ≤ T.tol+ε by linarith only [hb.margin,hd,hx _ hz])
  · intro z hz v hv
    exact (perturb_pair (g.first hp hz) (hw.osc _ hz _ hv) (g.first hp hv)).trans
      (show _ ≤ T.osc+ε by linarith only [hb.margin,hd'])
  intro z hz
  exact (perturb_pair (g.first hp hz) (hw.switch _ hz) (g.second hp hz)).trans
    (show _ ≤ T.osc+ε by linarith only [hb.margin,hd'])


end Hubbard.Compass

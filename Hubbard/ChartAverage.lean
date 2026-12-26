module

public import Hubbard.RecordedDirection
public import Hubbard.RetainedFlux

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
open XY hiding single energy term
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C A : ℝ} {R R' : Space (Site L)}



/-- A usable direction at the actual length sampled by the mesh. -/
structure Seen (p : Plane) (c h : ℝ) (v : Vector) : Prop where
  long : 2*c ≤ mag v
  near : ‖dir v-p.a‖ ≤ h

structure Cone (c h : ℝ) : Prop where
  positive : 0 < c
  small : h ≤ 1/6
  thin : 9*h ≤ c/8

theorem Seen.turn (hv : Seen p c h v) : Seen (Compass.turn p) c h v :=
  ⟨hv.long,hv.near⟩

theorem Seen.close (hv : Seen p c h v) (hb : Cone c h) (ht : mag v ≤ 3) :
    Close c (project2 (dot p.a v) (dot p.e v)) := by
  have h₁ : 1/2 ≤ dot p.a (dir v) := by
    linarith only [(abs_le.mp (axial p.ha hv.near)).1,hb.small]
  have h₂ := transverse p.he p.orth hv.near
  have ha (a : Vector) : dot a v = mag v*dot a (dir v) := by
    rw [← dot_smul,mag_dir]
  rw [Close,project2_re,project2_im,ha p.a,ha p.e,abs_mul,abs_of_nonneg (mag_nn v)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (mag_nn v),hv.long]
  exact (mul_le_mul ht h₂ (abs_nonneg _) (by norm_num)).trans (by linarith only [hb.thin])



def Bright (p : Plane) (c h : ℝ) (R : Space (Site L)) (j : ℕ) (o : Site L) :=
  ∀ i : Net (model j).m, Seen p c h (sample R (j^98) ((model j).loc o i))

theorem Bright.turn (h₁ : Bright p c h R j o) : Bright (Compass.turn p) c h R j o :=
  fun i => (h₁ i).turn

theorem Bright.root (h₁ : Bright p c h R j o) : Seen p c h (sample R (j^98) o) := by
  simpa only [Mesh.loc_tip] using h₁ (tip (model j).m 0)

theorem Bright.fine (h₁ : Bright p c h R j o) (hb : Cone c h)
    (hj : 0 < j^98) (hL : j^98 ≤ L+3) : Flux.fine p c R j o := by
  intro i
  change Close c (p.planar (Signal.coeff ((model j).loc o i) (j^98)) R)
  rw [sample_plane _ _ _ hL]
  exact (h₁ i).close hb (sample_mag _ _ hj hL)

theorem Bright.approx (h₁ : Bright p c h R j o) (hb : Cone c h)
    (hC : Flux.Levels n c C) (hm : UniformMesh c σ n K) (hj : Between n j)
    (hL : side n ≤ L+3) :
    |Flux.chart p C R j o - atPlane p (dir (sample R (j^98) o))| ≤ 1/(j:ℝ)^K := by
  have hi := (hj.place hm.high (s:=0) (by simp) hL).inside o
  rw [show Signal.walk o 0 = o from congrFun Flux.shift_zero _] at hi
  have hp := h₁.fine hb hi.pos hi.fits
  have hv : 0 < mag (sample R (j^98) o) := by linarith only [h₁.root.long,hb.positive]
  rw [Flux.chart,Calibrated.pure (hm.cert _ hj.1) hi hp (hC.gap hm hj) C le_rfl,
    ← sample_local (s:=j^98) p hi.fits hv]
  exact (Calibrated.clean (hm.cert _ hj.1) hi hp).trans (hm.drift _ hj.1)



def pixel (p : Plane) (C : ℝ) (R : Space (Site L)) (j : ℕ) (o : Site L) :=
  assemble p (Flux.chart p C R j o) (Flux.chart (turn p) C R j o)

def coarse (p : Plane) (C : ℝ) (R : Space (Site L)) (j s : ℕ) (o : Site L) :=
  mean (points o s) (pixel p C R j)

theorem Bright.pixel_lift (h₁ : Bright p c h R j o) (hb : Cone c h)
    (hC : Flux.Levels n c C) (hm : UniformMesh c σ n K) (hj : Between n j)
    (hL : side n ≤ L+3) :
    ‖pixel p C R j o - lift p (dir (sample R (j^98) o))‖ ≤ 2/(j:ℝ)^K := by
  rw [pixel,lift,assemble_sub]
  apply (assemble_bound ..).trans
  exact (add_le_add (h₁.approx hb hC hm hj hL)
    (h₁.turn.approx hb hC hm hj hL)).trans_eq (by ring)

theorem pixel_norm (p : Plane) (hC : 0 ≤ C) (R : Space (Site L)) (j : ℕ) (o : Site L) :
    ‖pixel p C R j o‖ ≤ 2*C := by
  rw [two_mul]
  exact (assemble_bound ..).trans (add_le_add (Flux.chart_bound _ hC _ _ _)
    (Flux.chart_bound _ hC _ _ _))

theorem coarse_norm (p : Plane) (hC : 0 ≤ C) (R : Space (Site L)) (j : ℕ)
    (o : Site L) (hs : 0 < s) (hL : s ≤ L+3) :
    ‖coarse p C R j s o‖ ≤ 2*C := mean_norm (live o hs hL) fun _ _ => pixel_norm p hC _ _ _


end Hubbard.Compass

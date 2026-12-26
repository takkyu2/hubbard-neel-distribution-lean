module

public import Hubbard.WindowContraction
public import Hubbard.FluxScore
public import Hubbard.SquareWeights
public import Hubbard.SpacePacking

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



def sample (R : Space (Site L)) (s : ℕ) (o : Site L) : Vector :=
  mean (points o s) fun i => measured (R i)

theorem live (o : Site L) (hs : 0 < s) (hL : s ≤ L+3) : (points o s).Nonempty :=
  card_pos.mp (by rw [nodes_card _ hL];positivity)

theorem mean_block (o : Site L) (hs : s ≤ L+3) (f : Site L → ℝ) :
    mean (points o s) f = Signal.block o s f := by
  rw [mean,nodes_card _ hs,smul_eq_mul,Signal.block,Nat.cast_pow,one_div]

theorem sample_axis (R : Space (Site L)) (o : Site L) (hs : s ≤ L+3) (a : Vector) :
    dot a (sample R s o) = Signal.block o s (Signal.obs a R) := by
  rw [sample,dot_mean,mean_block _ hs]; rfl

theorem sample_sense (R : Space (Site L)) (o : Site L) (hs : s ≤ L+3) (a : Vector) :
    sense (Signal.coeff o s) a R = dot a (sample R s o) := by
  rw [sample_axis _ _ hs,← Signal.coeff_avg];rfl

theorem sample_sq (R : Space (Site L)) (o : Site L) (hs : s ≤ L+3) :
    mag (sample R s o)^2 = Signal.blockSq o s R := by
  simp only [Signal.blockSq,Signal.spin,Fin.sum_univ_three,
    ← sample_axis R o hs,mag_sq]
  simp [Signal.coord,dot,sq]

theorem sample_plane (p : Plane) (R : Space (Site L)) (o : Site L) (hs : s ≤ L+3) :
    p.planar (Signal.coeff o s) R =
      project2 (dot p.a (sample R s o)) (dot p.e (sample R s o)) := by
  rw [Plane.planar_eq,sample_sense _ _ hs,sample_sense _ _ hs]

theorem sample_local (p : Plane) (hs : s ≤ L+3) (hu : 0 < mag (sample R s o)) :
    localChart p o s R = atPlane p (dir (sample R s o)) := by
  rw [localChart,sample_sense _ _ hs,sample_plane _ _ _ hs,plane_scaled p hu]



theorem measured_bound (v : Axis) : ‖measured v‖ ≤ 3/2 := by
  apply (norm_le_mag ..).trans
  apply le_of_sq_le_sq _ (by norm_num)
  simpa [mag_sq,dot,measured,← sq,m_norm] using
    (by norm_num : (9:ℝ)/4 ≤ (3/2)^2)

theorem sample_norm (R : Space (Site L)) (o : Site L) (hs : 0 < s) (hL : s ≤ L+3) :
    ‖sample R s o‖ ≤ 3/2 :=
  mean_norm (live _ hs hL) fun _ _ => measured_bound _

theorem sample_mag (R : Space (Site L)) (o : Site L) (hs : 0 < s) (hL : s ≤ L+3) :
    mag (sample R s o) ≤ 3 :=
  (mag_norm _).trans (by linarith only [sample_norm R o hs hL])

theorem sample_cont (o : Site L) (s : ℕ) : Continuous fun R => sample R s o := by
  unfold sample mean measured
  fun_prop


end Hubbard.Compass

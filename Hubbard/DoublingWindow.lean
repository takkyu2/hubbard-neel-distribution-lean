module

public import Hubbard.CellAlarm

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



/-- Positions of the four child windows for an arbitrary translate. -/
theorem corner_near (o : Site L) (s : ℕ) {t : Signal.Index} (ht : t ∈ Signal.grid 2) :
    Flux.Near s o (cellOrigin o s t) := by
  obtain ⟨h₁,h₂⟩ := in_grid.mp ht
  refine near_shift _ (in_grid.mpr ⟨?_,?_⟩)
  · exact Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul_right s (show t.1 ≤ 1 by omega))
  exact Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul_right s (show t.2 ≤ 1 by omega))

theorem live_two : (Signal.grid 2).Nonempty :=
  card_pos.mp (by rw [grid_size]; norm_num)

theorem sample_corners (R : Space (Site L)) (o : Site L) (hs : 0 < s) (hL : 2*s ≤ L+3) :
    sample R (2*s) o = mean (Signal.grid 2)
      (fun t => mag (sample R s (cellOrigin o s t)) • point R s (cellOrigin o s t)) := by
  simp only [point,mag_dir]
  exact square_tile o hs (by norm_num) hL (fun i => measured (R i))

theorem coarse_corners (p : Plane) (C : ℝ) (R : Space (Site L)) (j : ℕ) (o : Site L)
    (hs : 0 < s) (hL : 2*s ≤ L+3) :
    coarse p C R j (2*s) o = mean (Signal.grid 2)
      (fun t => coarse p C R j s (cellOrigin o s t)) :=
  square_tile o hs (by norm_num) hL (pixel p C R j)



theorem Good.unit (g : Good T F₀ C h R s o) (ht : 0 < T.base)
    (hy : Flux.Near (8*s) o y₀) : Direction (point R s y₀) :=
  dir_unit (ht.trans_le (g.long _ hy))

theorem Good.step (g : Good T F₀ C h R s o) (ht : 0 < T.base)
    (hy : Flux.Near (7*s) o y₀) (hs : 0 < s) (hL : 2*s ≤ L+3) :
    ‖point R (2*s) y₀-point R s y₀‖ ≤ 3*T.diam := by
  let f := fun t => point R s (cellOrigin y₀ s t)
  let w := fun t => mag (sample R s (cellOrigin y₀ s t))
  have hx := hy.mono (by omega : 7*s ≤ 8*s)
  have hc (t) (ht : t ∈ Signal.grid 2) : Flux.Near (8*s) o (cellOrigin y₀ s t) :=
    (hy.add (corner_near y₀ s ht)).mono (by omega)
  have hw : 0 < mean (Signal.grid 2) w :=
    ht.trans_le (mean_lower live_two fun t ht => g.long _ (hc t ht))
  have hd (t) (ht : t ∈ Signal.grid 2) : ‖f t - point R s y₀‖ ≤ T.diam :=
    g.diam _ (hc t ht) _ hx
  have he := blend_close (w₀:=w) (fun _ _ => mag_nn _) hd
  unfold point
  rw [sample_corners R y₀ hs hL]
  exact (dir_from (g.unit ht hx) hw le_rfl he).trans_eq (by field_simp)

theorem Works.step (g : Works T p C R s o) (hy : Flux.Near (7*s) o y₀)
    (hs : 0 < s) (hL : 2*s ≤ L+3) :
    ‖coarse p C R (2*T.mesh) (2*s) y₀-coarse p C R (2*T.mesh) s y₀‖ ≤ T.osc := by
  rw [coarse_corners p C R _ y₀ hs hL]
  refine mean_from live_two (fun t ht => ?_)
  exact g.osc _ ((hy.add (corner_near y₀ s ht)).mono (by omega)) _ (hy.mono (by omega))



/-- Mesh at the doubled side either stays put or doubles. -/
def Matches (T U : Rule) := U.mesh = T.mesh ∨ U.mesh = 2*T.mesh

theorem Works.crossing (g : Works T p C R s o) (g' : Works U p C R (2*s) z₀)
    (hm : Matches T U) (hy : Flux.Near (7*s) o y₀) (hz : Flux.Near (8*(2*s)) z₀ y₀)
    (hs : 0 < s) (hL : 2*s ≤ L+3) (hu : 0 ≤ U.osc) :
    ‖coarse p C R (2*U.mesh) (2*s) y₀-coarse p C R (2*T.mesh) s y₀‖ ≤ U.osc+T.osc := by
  have ht := g.step hy hs hL
  rcases hm with he|he
  · rw [he]
    exact ht.trans (le_add_of_nonneg_left hu)
  apply two_norm _ ht
  simpa only [he] using g'.switch y₀ hz


end Hubbard.Compass

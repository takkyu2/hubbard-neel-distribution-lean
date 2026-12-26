module

public import Hubbard.ChartAverage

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
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}



theorem mean_comm {κ : Type} (I : Finset ι) (J : Finset κ) (f : ι → κ → E) :
    mean I (fun i => mean J (f i)) = mean J (fun j => mean I (fun i => f i j)) := by
  simp only [mean,← Finset.smul_sum]
  rw [sum_comm,smul_comm]

theorem square_mean (o : Site L) (hL : s ≤ L+3) (F : Site L → E) :
    mean (points o s) F = mean (Signal.grid s) (fun v => F (walk o v)) := by
  rw [mean,mean,nodes_card _ hL,grid_size]
  exact congrArg _ (sum_image (nodes_inj o hL))

theorem square_coeff (o : Site L) (hL : s ≤ L+3) (F : Site L → E) :
    mean (points o s) F = ∑ i, Signal.coeff o s i • F i := by
  simp [mean,nodes_card _ hL,Signal.coeff,ite_smul,Finset.smul_sum,one_div]

theorem square_tile (o : Site L) (hs : 0 < s) (hn : 0 < n) (hL : n*s ≤ L+3)
    (F : Site L → E) :
    mean (points o (n*s)) F = mean (Signal.grid n)
      (fun i => mean (points (Flux.cellOrigin o s i) s) F) := by
  have hv := (Nat.le_mul_of_pos_left s hn).trans hL
  simp only [mean,nodes_card _ hL,nodes_card _ hv,grid_size,Flux.tile_sum o hs hL F,
    ← Finset.smul_sum,smul_smul,Nat.cast_mul,Nat.cast_pow,mul_pow,mul_inv]



theorem square_move (o : Site L) (hF : ∀ i, ‖F i‖ ≤ b) (ht : t₀ ∈ Signal.grid k)
    (hs : 0 < s) (hk : k ≤ s) (hL : s ≤ L+3) :
    ‖mean (points o s) F - mean (points o s) (fun i => F (walk i t₀))‖ ≤ 4*(k:ℝ)/s*b := by
  have hb := (norm_nonneg (F o)).trans (hF o)
  have he := Equiv.sum_comp (Equiv.addRight ((t₀.1:Coord L),(t₀.2:Coord L)))
    (fun i => Signal.coeff o s i • F i)
  change (∑ i, Signal.coeff o s (walk i t₀) • F (walk i t₀)) = _ at he
  rw [square_coeff o hL,square_coeff o hL,← he,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (shift_box ht o hs hk hL) hb)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)

theorem square_blur (o : Site L) (hF : ∀ i, ‖F i‖ ≤ b) (hk : 0 < k)
    (hs : k ≤ s) (hL : s ≤ L+3) :
    ‖mean (points o s) F - mean (points o s) (fun i => mean (points i k) F)‖ ≤
      4*(k:ℝ)/s*b := by
  have hi : (Signal.grid k).Nonempty := card_pos.mp (by rw [grid_size]; positivity)
  simp_rw [square_mean (s:=k) _ (hs.trans hL)]
  rw [mean_comm (points o s) (Signal.grid k) (fun i v => F (walk i v)),norm_sub_rev]
  apply mean_from hi
  intro t ht
  rw [norm_sub_rev]
  exact square_move o hF ht (hk.trans_le hs) hs hL



theorem sample_blur (R : Space (Site L)) (o : Site L) (hk : 0 < k)
    (hs : k ≤ s) (hL : s ≤ L+3) :
    ‖sample R s o - mean (points o s) (sample R k)‖ ≤ 6*(k:ℝ)/s :=
  (square_blur o (F:=fun i => measured (R i)) (fun i => measured_bound _) hk hs hL).trans_eq
    (by ring)

theorem coarse_blur (p : Plane) (hC : 0 ≤ C) (R : Space (Site L)) (j : ℕ)
    (o : Site L) (hk : 0 < k) (hs : k ≤ s) (hL : s ≤ L+3) :
    ‖coarse p C R j s o - mean (points o s) (coarse p C R j k)‖ ≤ 8*C*k/s :=
  (square_blur o (pixel_norm p hC R j) hk hs hL).trans_eq (by ring)


end Hubbard.Compass

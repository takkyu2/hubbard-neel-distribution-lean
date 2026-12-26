module

public import Hubbard.SpinPlane

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}


def mag (v : Vector) := √(dot v v)
def dir (v : Vector) := (mag v)⁻¹ • v

theorem dot_symm (u v : Vector) : dot u v = dot v u := by unfold dot;ring
theorem dot_add (u v w : Vector) : dot u (v+w) = dot u v + dot u w := by
  simp [dot];ring
theorem dot_sub (u v w : Vector) : dot u (v-w) = dot u v - dot u w := by
  simp [dot];ring
theorem dot_smul (x : ℝ) (u v : Vector) : dot u (x • v) = x*dot u v := by
  simp [dot];ring
theorem dot_sub_left (u v w : Vector) : dot (u-v) w = dot u w - dot v w := by
  simp [dot];ring

theorem dot_nn (u : Vector) : 0 ≤ dot u u := by
  simp only [dot,← sq]
  positivity

theorem mag_nn (u : Vector) : 0 ≤ mag u := sqrt_nonneg _

theorem mag_sq (u : Vector) : mag u ^ 2 = dot u u := sq_sqrt (dot_nn u)

theorem norm_le_mag (v : Vector) : ‖v‖ ≤ mag v := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  have h := mag_sq v
  rw [dot] at h
  have h' := mag_nn v
  refine ⟨le_of_sq_le_sq ?_ h',le_of_sq_le_sq ?_ h',le_of_sq_le_sq ?_ h'⟩ <;>
    rw [sq_abs] <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2.1,sq_nonneg v.2.2]

theorem norm_unit (hu : Direction u) : ‖u‖ ≤ 1 := by
  refine (norm_le_mag u).trans ?_
  simp [mag,dot_unit hu]

theorem dot_bound (u v : Vector) : |dot u v| ≤ 3*‖u‖*‖v‖ := by
  have he (x : Vector) : |x.1| ≤ ‖x‖ ∧ |x.2.1| ≤ ‖x‖ ∧ |x.2.2| ≤ ‖x‖ := by
    simp only [Prod.norm_def,Real.norm_eq_abs]
    exact ⟨le_max_left ..,le_trans (le_max_left ..) (le_max_right ..),
      le_trans (le_max_right ..) (le_max_right ..)⟩
  have hm {p q : ℝ} (hp : |p| ≤ ‖u‖) (hq : |q| ≤ ‖v‖) :
      |p*q| ≤ ‖u‖*‖v‖ := (abs_mul ..).le.trans (mul_le_mul hp hq (abs_nonneg _) (norm_nonneg _))
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (hm (he u).1 (he v).1) (hm (he u).2.1 (he v).2.1))) (hm (he u).2.2 (he v).2.2))
  exact le_of_eq (by ring)



theorem mag_norm (u : Vector) : mag u ≤ 2*‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mag_sq]
  linarith only [le_abs_self (dot u u),dot_bound u u,sq_nonneg ‖u‖]

theorem cauchy (u v : Vector) : |dot u v| ≤ mag u * mag v := by
  apply le_of_sq_le_sq _ (mul_nonneg (mag_nn _) (mag_nn _))
  rw [sq_abs,mul_pow,mag_sq,mag_sq]
  have h := dot_nn (cross u v)
  rw [cross_sq] at h
  linarith

theorem mag_diff (u v : Vector) : |mag u-mag v| ≤ mag (u-v) := by
  apply le_of_sq_le_sq _ (mag_nn _)
  rw [sq_abs,mag_sq,dot_sub,dot_sub_left,dot_sub_left,dot_symm v u]
  linarith only [mag_sq u,mag_sq v,(le_abs_self _).trans (cauchy u v)]

theorem mag_lip (u v : Vector) : |mag u-mag v| ≤ 2*‖u-v‖ :=
  (mag_diff ..).trans (mag_norm _)

theorem dir_unit (hu : 0 < mag u) : Direction (dir u) := by
  have hd : dot (dir u) (dir u) = 1 := by
    rw [dir,dot_smul,dot_symm,dot_smul,← mag_sq]
    field_simp
  simpa only [dot,Direction,← sq] using hd

theorem mag_dir (u : Vector) : mag u • dir u = u := by
  rcases (mag_nn u).eq_or_lt with h|h
  · have hu := norm_le_mag u
    rw [← h] at hu ⊢
    rw [zero_smul,norm_le_zero_iff.mp hu]
  rw [dir,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem dir_norm (u : Vector) : ‖dir u‖ ≤ 1 := by
  rcases (mag_nn u).eq_or_lt with h|h
  · simp [dir,← h]
  exact norm_unit (dir_unit h)



theorem dir_bound (u v : Vector) : mag u * ‖dir u-dir v‖ ≤ 3*‖u-v‖ := by
  have he : mag u • (dir u-dir v) = (u-v) + (mag v-mag u) • dir v := by
    rw [smul_sub,sub_smul,mag_dir,mag_dir]
    abel
  rw [← Real.norm_of_nonneg (mag_nn u),← norm_smul,he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
  have ht := mul_le_of_le_one_right (abs_nonneg (mag u-mag v)) (dir_norm v)
  linarith only [ht,mag_lip u v]

theorem dir_lip (hm : 0 < m) (hu : m ≤ mag u) (v : Vector) :
    ‖dir u-dir v‖ ≤ 3/m*‖u-v‖ := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (dir_bound u v)

theorem mag_unit (hu : Direction u) : mag u = 1 := by simp [mag,dot_unit hu]

theorem mag_smul (x : ℝ) (u : Vector) : mag (x • u) = |x| * mag u := by
  unfold mag
  rw [dot_smul,dot_symm,dot_smul,← mul_assoc,← sq,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]

theorem cont_mag : Continuous mag := by
  unfold mag dot
  fun_prop


end Hubbard.Compass

module

public import Hubbard.OrthogonalChart

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}


def gain (x y : ℝ) := y/(1-x^2) - 1

theorem pole_le (h : |x| ≤ 1/2) : 1/2 ≤ 1-x^2 := by
  rw [abs_le] at h
  nlinarith [h.1,h.2]

theorem sq_step (hx : |x| ≤ 1/2) (hz : |z| ≤ 1/2) :
    |x^2-z^2| ≤ |x-z| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((abs_add_le ..).trans (by linarith))

theorem gain_small (hh : h ≤ 1/6) (hx : |x| ≤ 3*h) (hy : |y-1| ≤ 3*h) :
    |gain x y| ≤ 12*h := by
  have hx' : |x| ≤ 1/2 := by linarith
  have hx'' : x^2 ≤ 3*h := by
    have hs := sq_step hx' (z:=0) (by norm_num)
    simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg x)] at hs
    exact hs.trans hx
  have hd := pole_le hx'
  have hp : 0 < 1-x^2 := by linarith
  have he : gain x y = ((y-1)+x^2)/(1-x^2) := by
    unfold gain
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (sq_nonneg x)]
  have h₁ : 0 ≤ h := by linarith [abs_nonneg x]
  linarith only [hy,hx'',mul_le_mul_of_nonneg_left hd h₁]

theorem reciprocal_step (hx : |x| ≤ 1/2) (hz : |z| ≤ 1/2) :
    |(1-x^2)⁻¹-(1-z^2)⁻¹| ≤ 4*|x-z| := by
  have h₁ := pole_le hx
  have h₂ := pole_le hz
  have h₃ : 0 < 1-x^2 := by linarith
  have h₄ : 0 < 1-z^2 := by linarith
  have h₅ := mul_le_mul h₁ h₂ (by norm_num) h₃.le
  rw [inv_sub_inv h₃.ne' h₄.ne',abs_div,abs_of_pos (mul_pos h₃ h₄),
    div_le_iff₀ (mul_pos h₃ h₄),show 1-z^2-(1-x^2) = x^2-z^2 by ring]
  linarith only [sq_step hx hz,mul_le_mul_of_nonneg_left h₅ (abs_nonneg (x-z))]



theorem gain_step {w : ℝ} (hx : |x| ≤ 1/2) (hz : |z| ≤ 1/2) (hw : |w| ≤ 2)
    (hxz : |x-z| ≤ 3*d) (hyw : |y-w| ≤ 3*d) :
    |gain x y-gain z w| ≤ 30*d := by
  have h₀ : 0 ≤ d := by linarith [abs_nonneg (x-z)]
  have he : gain x y-gain z w =
      (y-w)/(1-x^2) + w*((1-x^2)⁻¹-(1-z^2)⁻¹) := by
    unfold gain
    simp only [div_eq_mul_inv]
    ring
  have hp := pole_le hx
  have hp' : 0 < 1-x^2 := by linarith
  have h₁ : |(y-w)/(1-x^2)| ≤ 6*d := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith only [hyw,mul_le_mul_of_nonneg_left hp h₀]
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have h₂ := mul_le_mul hw (reciprocal_step hx hz) (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂,hxz]

theorem fraction_step {w : ℝ} (hh : h ≤ 1/6) (hx : |x| ≤ 3*h) (hz : |z| ≤ 3*h)
    (hy : |y-1| ≤ 3*h) (hw : |w-1| ≤ 3*h)
    (hxz : |x-z| ≤ 3*d) (hyw : |y-w| ≤ 3*d) :
    |x*y/(1-x^2)-z*w/(1-z^2)-(x-z)| ≤ 126*h*d := by
  have h₀ : 0 ≤ h := by linarith [abs_nonneg x]
  have hw' : |w| ≤ 2 := by rw [abs_le] at hw ⊢;constructor <;> linarith
  have he : x*y/(1-x^2)-z*w/(1-z^2)-(x-z) =
      (x-z)*gain x y + z*(gain x y-gain z w) := by
    unfold gain
    simp only [div_eq_mul_inv]
    ring
  have h₁ := gain_small hh hx hy
  have h₂ := gain_step (by linarith : |x| ≤ 1/2) (by linarith : |z| ≤ 1/2) hw' hxz hyw
  have h₃ := mul_le_mul hxz h₁ (abs_nonneg _) ((abs_nonneg _).trans hxz)
  have h₄ := mul_le_mul hz h₂ (abs_nonneg _) (by positivity)
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  linarith only [h₃,h₄]


end Hubbard.Compass

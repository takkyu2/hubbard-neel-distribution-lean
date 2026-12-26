module

public import Hubbard.FractionStep

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}


/-- Values on the unit sphere. The pole is excluded by the cap condition. -/
def atPlane (p : Plane) (u : Vector) := dot p.t u * dot p.a u/(1-dot p.t u ^ 2)

def lift (p : Plane) (u : Vector) := assemble p (atPlane p u) (atPlane (turn p) u)

theorem plane_ratio (p : Plane) (hu : Direction u) :
    ((dot p.t u : ℂ) / project2 (dot p.a u) (dot p.e u)).re = atPlane p u := by
  have h := parseval p u
  rw [dot_unit hu] at h
  have he : dot p.a u * dot p.a u + dot p.e u * dot p.e u = 1 - dot p.t u ^ 2 := by
    linarith
  simp [atPlane,Complex.div_re,Complex.normSq_apply,he]

theorem plane_scaled (p : Plane) (hu : 0 < mag u) :
    ((dot p.t u : ℂ) / project2 (dot p.a u) (dot p.e u)).re = atPlane p (dir u) := by
  rw [← plane_ratio p (dir_unit hu)]
  have h₁ : dot p.t u = mag u * dot p.t (dir u) := by rw [← dot_smul,mag_dir]
  have h₂ : project2 (dot p.a u) (dot p.e u) =
      (mag u:ℂ)*project2 (dot p.a (dir u)) (dot p.e (dir u)) := by
    have ha : dot p.a u = mag u * dot p.a (dir u) := by rw [← dot_smul,mag_dir]
    have he : dot p.e u = mag u * dot p.e (dir u) := by rw [← dot_smul,mag_dir]
    rw [ha,he]
    unfold project2
    push_cast
    ring
  rw [h₁,h₂,Complex.ofReal_mul,mul_div_mul_left _ _ (by exact_mod_cast hu.ne' : (mag u:ℂ) ≠ 0)]

theorem plane_residual (hh : h ≤ 1/6) (hu : ‖u-p.a‖ ≤ h) (hv : ‖v-p.a‖ ≤ h) :
    |atPlane p u - atPlane p v - dot p.t (u-v)| ≤ 126*h*‖u-v‖ := by
  rw [dot_sub]
  exact fraction_step hh (transverse p.ht (dot_cross ..) hu)
    (transverse p.ht (dot_cross ..) hv) (axial p.ha hu) (axial p.ha hv)
    (dot_step p.ht u v) (dot_step p.ha u v)



theorem lift_residual (hh : h ≤ 1/6) (hu : Direction u) (hv : Direction v)
    (ha : ‖u-p.a‖ ≤ h) (hb : ‖v-p.a‖ ≤ h) :
    ‖lift p u-lift p v-(u-v)‖ ≤ 255*h*‖u-v‖ := by
  let y := dot p.a (u-v) • p.a
  have ht : ‖y‖ ≤ 3*h*‖u-v‖ := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,dot_sub]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_unit p.ha)).trans
      (axial_step hu hv ha hb)
  have he : lift p u-lift p v-(u-v) = lift p u-lift p v-
      assemble p (dot p.t (u-v)) (dot (turn p).t (u-v)) - y := by
    rw [assemble_exact]
    unfold y
    abel
  rw [he]
  apply (norm_sub_le ..).trans
  rw [lift,lift,assemble_sub,assemble_sub]
  apply (add_le_add (assemble_bound ..) ht).trans
  linarith only [plane_residual hh ha hb,plane_residual (p:=turn p) hh ha hb]



theorem lift_both (hh : h ≤ 1/6) (hu : Direction u) (hv : Direction v)
    (ha : ‖u-p.a‖ ≤ h) (hb : ‖v-p.a‖ ≤ h) :
    |‖lift p u-lift p v‖-‖u-v‖| ≤ 255*h*‖u-v‖ :=
  (abs_norm_sub_norm_le ..).trans (lift_residual hh hu hv ha hb)

theorem lift_inverse (hh : h ≤ 1/510) (hu : Direction u) (hv : Direction v)
    (ha : ‖u-p.a‖ ≤ h) (hb : ‖v-p.a‖ ≤ h) :
    ‖u-v‖ ≤ 2*‖lift p u-lift p v‖ := by
  have he := (abs_le.mp (lift_both (by linarith : h ≤ 1/6) hu hv ha hb)).1
  linarith only [he,mul_le_mul_of_nonneg_right hh (norm_nonneg (u-v))]

theorem lift_lip (hh : h ≤ 1/510) (hu : Direction u) (hv : Direction v)
    (ha : ‖u-p.a‖ ≤ h) (hb : ‖v-p.a‖ ≤ h) :
    ‖lift p u-lift p v‖ ≤ 2*‖u-v‖ := by
  have he := (abs_le.mp (lift_both (by linarith : h ≤ 1/6) hu hv ha hb)).2
  linarith only [he,mul_le_mul_of_nonneg_right hh (norm_nonneg (u-v)),norm_nonneg (u-v)]


end Hubbard.Compass

module

public import Hubbard.OrientationMetric

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}


theorem cross_swap (u v : Vector) : cross u v = -cross v u := by
  ext <;> simp [cross] <;> ring

theorem decompose (a e t u : Vector) :
    dot a (cross e t) • u =
      dot a u • cross e t + dot e u • cross t a + dot t u • cross a e := by
  ext <;> simp [dot,cross] <;> ring

theorem frame (p : Plane) (u : Vector) :
    dot p.a u • p.a + dot p.e u • p.e + dot p.t u • p.t = u := by
  have h := decompose p.a p.e p.t u
  rw [p.et_cross,cross_swap p.t,p.at_cross,neg_neg,dot_unit p.ha,one_smul] at h
  exact h.symm

theorem parseval (p : Plane) (u : Vector) :
    dot p.a u ^ 2 + dot p.e u ^ 2 + dot p.t u ^ 2 = dot u u := by
  have h := congrArg (fun v => dot u v) (frame p u)
  change dot u _ = dot u u at h
  rw [dot_add,dot_add,dot_smul,dot_smul,dot_smul,dot_symm u p.a,dot_symm u p.e,
    dot_symm u p.t] at h
  simpa only [sq] using h

def turn (p : Plane) : Plane := ⟨p.a,p.t,p.ha,p.ht,dot_cross ..⟩

@[simp] theorem turn_a (p : Plane) : (turn p).a = p.a := rfl
@[simp] theorem turn_e (p : Plane) : (turn p).e = p.t := rfl
@[simp] theorem turn_t (p : Plane) : (turn p).t = -p.e := p.at_cross



theorem dot_radius (hv : ‖v‖ ≤ h) (u : Vector) : |dot v u| ≤ 3*h*‖u‖ :=
  (dot_bound _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem dot_step (ha : Direction a) (u v : Vector) :
    |dot a u - dot a v| ≤ 3*‖u-v‖ := by
  rw [← dot_sub]
  simpa only [mul_one] using dot_radius (norm_unit ha) (u-v)

theorem axial (ha : Direction a) (hu : ‖u-a‖ ≤ h) : |dot a u - 1| ≤ 3*h := by
  rw [← dot_unit ha]
  exact (dot_step ha _ _).trans (by linarith)

theorem transverse (ht : Direction t) (ho : dot a t = 0)
    (hu : ‖u-a‖ ≤ h) : |dot t u| ≤ 3*h := by
  have he := dot_step ht u a
  rw [dot_symm t a,ho,sub_zero] at he
  exact he.trans (by linarith)

theorem axial_step (hu : Direction u) (hv : Direction v) (hu' : ‖u-a‖ ≤ h)
    (hv' : ‖v-a‖ ≤ h) : |dot a u-dot a v| ≤ 3*h*‖u-v‖ := by
  rw [norm_sub_rev] at hu' hv'
  have h₁ := abs_le.mp (dot_radius hu' (u-v))
  have h₂ := abs_le.mp (dot_radius hv' (u-v))
  simp only [dot_sub_left,dot_sub,dot_unit hu,dot_unit hv,dot_symm v u] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def assemble (p : Plane) (x y : ℝ) : Vector := x • p.t - y • p.e

theorem assemble_exact (p : Plane) (u : Vector) :
    assemble p (dot p.t u) (dot (turn p).t u) = u - dot p.a u • p.a := by
  have ht : dot (turn p).t u = - dot p.e u := by rw [turn_t];simp [dot];ring
  rw [assemble,ht,neg_smul,sub_neg_eq_add,eq_sub_iff_add_eq]
  exact (by rw [add_comm _ (dot p.a u • p.a),add_comm (dot p.t u • p.t),← add_assoc,frame])



theorem assemble_bound (p : Plane) (x y : ℝ) : ‖assemble p x y‖ ≤ |x|+|y| := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (norm_unit p.ht))
    (mul_le_of_le_one_right (abs_nonneg _) (norm_unit p.he))

theorem assemble_sub (p : Plane) (x y z w : ℝ) :
    assemble p x y - assemble p z w = assemble p (x-z) (y-w) := by
  simp only [assemble,sub_smul]
  abel

theorem assemble_add (p : Plane) (x y z w : ℝ) :
    assemble p x y + assemble p z w = assemble p (x+z) (y+w) := by
  simp only [assemble,add_smul]
  abel

theorem assemble_scale (p : Plane) (x y z : ℝ) :
    x • assemble p y z = assemble p (x*y) (x*z) := by
  simp only [assemble,smul_sub,smul_smul]

theorem assemble_sum {ι : Type} (p : Plane) (I : Finset ι) (x y : ι → ℝ) :
    ∑ i ∈ I, assemble p (x i) (y i) = assemble p (∑ i ∈ I, x i) (∑ i ∈ I, y i) := by
  simp only [assemble,sum_sub_distrib,sum_smul]


end Hubbard.Compass

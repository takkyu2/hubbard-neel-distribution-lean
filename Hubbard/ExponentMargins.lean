module

public import Hubbard.SlopeDegree

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}

def small (x : ℝ) := powR x (1/10000)
def halfSmall (x : ℝ) := powR x (1/20000)
def basic (x : ℝ) := powR x (-106/100)

theorem small_ok (x : ℝ) : Cap x (small x) (1/10000) := generated _ _

theorem Huge.factor (h : Huge x) : 100*x ≤ halfSmall x := by
  have hv : 25 ≤ 1/40000*x := by unfold Huge at h;linarith
  have ht : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h₁ : 4000000 ≤ powR x (1/40000) := by
    refine le_trans (b:=(2:ℝ)^25) (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht _).trans ?_)
    rw [← exp_nat_mul,powR,exp_le_exp]
    push_cast
    linarith
  have h₂ : 1/40000*x ≤ powR x (1/40000) := le_trans (by linarith : 1/40000*x ≤ 1/40000*x+1)
    (add_one_le_exp _)
  rw [halfSmall,show (1/20000:ℝ) = 1/40000+1/40000 by norm_num,powR_add]
  exact le_trans (by linarith : 100*x ≤ 4000000*(1/40000*x))
    (mul_le_mul h₁ h₂ (by linarith) (pos _ _).le)

theorem Huge.logit (h : Huge x) : 100*x * halfSmall x ≤ small x :=
  le_trans (mul_le_mul_of_nonneg_right h.factor (pos _ _).le)
    (by unfold halfSmall small;rw [← powR_add];norm_num)

theorem Huge.basic_range (h : Huge x) : 0 ≤ basic x ∧ basic x ≤ 1 :=
  ⟨(pos _ _).le,by
    simpa only [basic,powR_zero] using powR_mono h.nn (by norm_num : (-106/100:ℝ) ≤ 0)⟩

theorem inv_cap (x : ℝ) (h : powR x a ≤ y) : Cap x y⁻¹ (-a) :=
  ⟨inv_nonneg.mpr ((pos _ _).le.trans h),by rw [powR_neg];simpa only [one_div] using one_div_le_one_div_of_le (pos _ _) h⟩

theorem Cap.unit (h : Cap x y a) (hx : Huge x) (ha : a ≤ 0) : y ≤ 1 :=
  by simpa only [powR_zero] using (h.relax hx.nn ha).2

theorem Cap.half (h : Cap x y a) (hx : Huge x) (ha : a+1/10000 ≤ 0) : y ≤ 1/2 := by
  have hu := (h.mul (hx.num (y:=2) (by norm_num) (by norm_num))).unit hx ha
  linarith

theorem Cap.combine (hx : Huge x) (h : Cap x W (1/10000)) : W * basic x ≤ 1 :=
  (h.mul (generated x (-106/100))).unit hx (by norm_num)

end Hubbard.Cascade

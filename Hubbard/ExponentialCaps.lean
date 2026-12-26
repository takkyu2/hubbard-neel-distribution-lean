module

public import Hubbard.ControlStages

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}

def powR (x a : ℝ) := exp (a*x)

theorem pos (x a : ℝ) : 0 < powR x a := exp_pos _

@[simp] theorem powR_zero (x : ℝ) : powR x 0 = 1 := by simp [powR]

theorem powR_mono (hx : 0 ≤ x) (h : a ≤ b) : powR x a ≤ powR x b :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hx)

theorem powR_add (x a b : ℝ) : powR x (a+b) = powR x a * powR x b := by
  rw [powR,powR,powR,add_mul,exp_add]

theorem powR_neg (x a : ℝ) : powR x (-a) = (powR x a)⁻¹ := by
  rw [powR,powR,neg_mul,exp_neg]

theorem powR_pow (x a : ℝ) (n : ℕ) : powR x a ^ n = powR x ((n:ℝ)*a) := by
  rw [powR,powR,← exp_nat_mul,mul_assoc]

def Huge (x : ℝ) : Prop := 1000000 ≤ x

theorem Huge.nn (h : Huge x) : 0 ≤ x := le_trans (by norm_num) h

theorem Huge.slack (h : Huge x) : 10^20 ≤ powR x (1/10000) := by
  have : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine le_trans (b:=(2:ℝ)^100) (by norm_num) ((pow_le_pow_left₀ (by norm_num) this _).trans ?_)
  rw [← exp_nat_mul,powR,exp_le_exp]
  unfold Huge at h
  push_cast
  linarith

def Cap (x y a : ℝ) : Prop := 0 ≤ y ∧ y ≤ powR x a

def Bulk (x k y a : ℝ) : Prop := y ≤ k * powR x a

theorem generated (x a : ℝ) : Cap x (powR x a) a := ⟨(pos x a).le,le_rfl⟩

theorem Cap.relax (h : Cap x y a) (hx : 0 ≤ x) (he : a ≤ b) : Cap x y b :=
  ⟨h.1,h.2.trans (powR_mono hx he)⟩

theorem Cap.mul (h : Cap x y a) (g : Cap x z b) : Cap x (y*z) (a+b) :=
  ⟨mul_nonneg h.1 g.1,by rw [powR_add];exact mul_le_mul h.2 g.2 g.1 (pos x a).le⟩

theorem Cap.pow (h : Cap x y a) (n : ℕ) : Cap x (y^n) ((n:ℝ)*a) :=
  ⟨pow_nonneg h.1 _,by rw [← powR_pow];exact pow_le_pow_left₀ h.1 h.2 _⟩

theorem Huge.num (h : Huge x) (ha : 0 ≤ y) (hb : y ≤ 10^20) : Cap x y (1/10000) :=
  ⟨ha,hb.trans h.slack⟩

theorem Cap.add (h : Cap x y a) (g : Cap x z b) (hx : Huge x)
    (ha : a ≤ c) (hb : b ≤ c) : Cap x (y+z) (c+1/10000) := by
  have hle := add_le_add (h.relax hx.nn ha).2 (g.relax hx.nn hb).2
  rw [← mul_two] at hle
  refine ⟨add_nonneg h.1 g.1,hle.trans ?_⟩
  rw [powR_add]
  exact mul_le_mul_of_nonneg_left ((by norm_num : (2:ℝ) ≤ 10^20).trans hx.slack) (pos x c).le

theorem Bulk.relax (h : Bulk x k y a) (hx : 0 ≤ x) (hk : 0 ≤ k) (he : a ≤ b) : Bulk x k y b :=
  le_trans h (mul_le_mul_of_nonneg_left (powR_mono hx he) hk)

theorem Bulk.mul (h : Bulk x k y a) (g : Cap x z b) (hk : 0 ≤ k) : Bulk x k (y*z) (a+b) := by
  unfold Bulk at *
  rw [powR_add,← mul_assoc]
  exact mul_le_mul h g.2 g.1 (mul_nonneg hk (pos x a).le)

theorem Bulk.left (h : Bulk x k y a) (g : Cap x z b) (hk : 0 ≤ k) : Bulk x k (z*y) (a+b) :=
  mul_comm y z ▸ h.mul g hk

theorem Bulk.add (h : Bulk x k y a) (g : Bulk x k z b) (hx : Huge x) (hk : 0 ≤ k)
    (ha : a ≤ c) (hb : b ≤ c) : Bulk x k (y+z) (c+1/10000) := by
  have hle := add_le_add (show y ≤ k * powR x c from h.relax hx.nn hk ha)
    (show z ≤ k * powR x c from g.relax hx.nn hk hb)
  rw [← mul_two] at hle
  unfold Bulk
  rw [powR_add,← mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_left ((by norm_num : (2:ℝ) ≤ 10^20).trans hx.slack)
    (mul_nonneg hk (pos x c).le))

end Hubbard.Cascade

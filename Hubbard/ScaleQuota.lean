module

public import Hubbard.TiltedCounts

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
open Counts
variable {Ω ι : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure ν] {I : Finset ι} {E : ι → Set Ω} {P : Finset ι → Prop}
    {m n d₀ : ℕ}

def tiltCap (x k : ℝ) := k*powR x (8004/10000)
def quota (x k y : ℝ) := k*powR (x-y) (81/100)
def quotaN (x k y : ℝ) := ⌈quota x k y⌉₊

theorem quota_weight (x k y : ℝ) :
    powR y (81/100)*quota x k y = k*powR x (81/100) := by
  rw [quota,mul_left_comm, powR,powR,powR,← exp_add]
  ring_nf

theorem quota_lower (hx : Huge x) (hk : 1 ≤ k) (hy : y ≤ 94/100*x) :
    k ≤ quota x k y := by
  have := hx.nn
  exact le_mul_of_one_le_right (zero_le_one.trans hk) (one_le_exp (by linarith))

theorem quota_upper (hx : Huge x) (hk : 1 ≤ k) (hy : y ≤ 94/100*x) :
    powR y (81/100)*quotaN x k y ≤ 2*(k*powR x (81/100)) := by
  have hh := hk.trans (quota_lower hx hk hy)
  have hu := Nat.ceil_lt_add_one (zero_le_one.trans hh)
  rw [← quota_weight x k y,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pos _ _).le
  unfold quotaN
  linarith

theorem Huge.tilt (hx : Huge x) (hk : 1 ≤ k) : 3*x ≤ tiltCap x k := by
  have he : 4 ≤ powR x (1/10000) := (by norm_num : (4:ℝ) ≤ 10^20).trans hx.slack
  have hd := add_one_le_exp (8/10*x)
  apply le_trans _ (le_mul_of_one_le_left (pos x _).le hk)
  apply le_trans _ (powR_mono hx.nn (by norm_num : (1/10000:ℝ)+8/10 ≤ 8004/10000))
  rw [powR_add]
  exact le_trans (by linarith only [hd,hx.nn] : 3*x ≤ 4*exp (8/10*x))
    (mul_le_mul_of_nonneg_right he (exp_pos _).le)

theorem quota_mass (hx : Huge x) (hk : 1 ≤ k) (hy : y ≤ 94/100*x)
    (ha : powR y (8/10) ≤ a) :
    2*(3*x+tiltCap x k) ≤ quotaN x k y * a := by
  have he : 4 ≤ powR x (1/10000) := (by norm_num : (4:ℝ) ≤ 10^20).trans hx.slack
  have ht : 2*(3*x+tiltCap x k) ≤ 4*tiltCap x k := by linarith only [hx.tilt hk]
  apply ht.trans
  apply le_trans _ (mul_le_mul (Nat.le_ceil (quota x k y)) ha (pos _ _).le
    (Nat.cast_nonneg _))
  rw [tiltCap,quota,mul_left_comm (4:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hk)
  apply (mul_le_mul_of_nonneg_right he (pos _ _).le).trans
  simp only [powR,← exp_add,exp_le_exp]
  linarith [hx.nn]

theorem intermediate (hx : Huge x) (hk : 1 ≤ k) (hy : y ≤ 94/100*x)
    (ha : powR y (8/10) ≤ a) (hl : 2*(3*x+1) ≤ a)
    (hi : Bulk x k I.card 3) (h : Tail μ I E P n a)
    (hp : Packable I P d₀) (he : ∀ j ∈ I, MeasurableSet (E j))
    (hd : Bias.Dominated μ ν (tiltCap x k)) (hn : n ≤ quotaN x k y)
    (hb : (d₀:ℝ) ≤ powR x (1/10000)) :
    Bulk x k (powR y (81/100) * ∑ j ∈ I, ν.real (E j)) (8103/10000) := by
  have hm : k ≤ quotaN x k y := (quota_lower hx hk hy).trans (Nat.le_ceil _)
  exact weighted_count hx (zero_le_one.trans hk) h hp he hd hn
    (le_trans hi (mul_le_mul_of_nonneg_right hm (exp_pos _).le)) hl (quota_mass hx hk hy ha)
    (pos _ _).le (quota_upper hx hk hy) hb

end Hubbard.Cascade

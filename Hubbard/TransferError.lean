module

public import Hubbard.TransferFee

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}

theorem Between.high (hj : Between n j) (h : Large n) :
    (1/2:ℝ)^(model j).h ≤ exp (-(4*(n:ℝ)^102)) := by
  have hg : (1/2:ℝ)^2 ≤ exp (-1) := by
    rw [exp_neg,← one_div,le_div_iff₀ (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hm : 2*(4*n^102) ≤ j^200 := by
    calc
      _ = 8*n^102 := by ring
      _ ≤ n*n^102 := Nat.mul_le_mul_right _ (le_trans (by norm_num) h.hundred)
      _ = n^103 := by ring
      _ ≤ n^200 := Nat.pow_le_pow_right h.one (by norm_num)
      _ ≤ _ := Nat.pow_le_pow_left hj.1 _
  apply (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hm).trans
  rw [pow_mul]
  apply (pow_le_pow_left₀ (by norm_num) hg _).trans
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith

theorem Large.wave (h : Large n) (hσ : 0 < σ) (hn : 4 ≤ σ*n) :
    exp (-(σ * ((n:ℝ)^109)^Trig.order)) ≤ exp (-(4*(n:ℝ)^102)) := by
  have ht : (n:ℝ)^103 ≤ ((n:ℝ)^109)^Trig.order := by
    rw [← rpow_natCast_mul (Nat.cast_nonneg _),← Real.rpow_natCast]
    exact rpow_le_rpow_of_exponent_le h.real_one (by unfold Trig.order;norm_num)
  rw [exp_le_exp,neg_le_neg_iff]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hσ.le)
  linarith only [mul_le_mul_of_nonneg_right hn (pow_nonneg (Nat.cast_nonneg n) 102)]

theorem Large.slack (h : Large n) :
    11 * exp ((n:ℝ)^63) * exp (-(4*(n:ℝ)^102)) ≤ exp (-((n:ℝ)^102)) := by
  have hs := e_mul (exp_pos _).le
    (e_mul (exp_pos _).le (e_bound (le_refl (11:ℝ))) (le_refl (exp ((n:ℝ)^63))))
    (le_refl (exp (-(4*(n:ℝ)^102))))
  apply hs.trans
  rw [exp_le_exp]
  have hv := pow_le_pow_right₀ h.real_one (by norm_num : 63 ≤ 102)
  have ht : (n:ℝ) ≤ (n:ℝ)^102 := by
    simpa only [pow_one] using pow_le_pow_right₀ h.real_one (by norm_num : 1 ≤ 102)
  linarith only [h.real,hv,ht]

theorem Between.err (hj : Between n j) (hk : Between n k) (h : Large n)
    (hσ : 0 < σ) (hn : 4 ≤ σ*n) :
    (model j).error (model k) σ ((n:ℝ)^109) (allowance j) (allowance k) ≤
      exp (-((n:ℝ)^102)) := by
  have h₁ := mul_le_mul (hj.high h) (hk.cost h) (by unfold allowance;positivity) (by positivity)
  have h₂ := mul_le_mul (hj.cost h) (hk.high h) (by positivity) (by positivity)
  have h₃ := mul_le_mul (hj.transfer hk h) (h.wave hσ hn) (by positivity) (by positivity)
  unfold Mesh.error tailError
  apply le_trans _ h.slack
  linarith only [h₁,h₂,h₃]

end Hubbard.Weave

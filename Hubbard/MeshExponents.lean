module

public import Hubbard.MeshClipping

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

theorem e_bound (hx : x ≤ y) : x ≤ exp y := by linarith only [hx,Real.add_one_le_exp y]

theorem e_mul (hy : 0 ≤ y) (hu : x ≤ exp a) (hv : y ≤ exp b) :
    x*y ≤ exp (a+b) := by
  rw [exp_add]
  exact mul_le_mul hu hv hy (by positivity)

theorem e_pow (hx : 0 ≤ x) (hu : x ≤ exp a) (k : ℕ) :
    x^k ≤ exp (k*a) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx hu _

theorem e_succ (hx : 0 ≤ x) (hu : x ≤ exp a) (ha : 0 ≤ a) :
    x+1 ≤ exp (a+1) := by
  rw [exp_add]
  have h := Real.add_one_le_exp 1
  nlinarith [Real.one_le_exp ha]

theorem power_succ (hx : 0 ≤ x) (k : ℕ) : x^k+1 ≤ exp (k*x + 1) :=
  e_succ (by positivity) (e_pow hx (e_bound le_rfl) k) (by positivity)

theorem small_growth {k : ℕ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : 2 * (k:ℝ) * x ≤ y) : (1+x)^k ≤ 1+y := by
  have h₀ : 0 ≤ (k:ℝ)*x := by positivity
  have h₁ : (k:ℝ)*x ≤ 1/2 := by linarith only [h,hy]
  apply (e_pow (by positivity) (show 1+x ≤ exp x by rw [add_comm]; exact add_one_le_exp _) k).trans
  apply (exp_bound_div_one_sub_of_interval h₀ (by linarith)).trans
  apply (div_le_iff₀ (by linarith : 0 < 1-(k:ℝ)*x)).mpr
  linarith only [h,mul_le_of_le_one_right h₀ hy]

theorem precision (hn : 1 ≤ (n:ℝ)) (hp : 0 ≤ P) (hp' : P ≤ n)
    (hr : 0 ≤ ρ) (hv : 80 ≤ (1-ρ)*n) :
    (1 + P*ρ^(n^2))^(2*(n^70+1)) ≤ 1 + exp (-(n:ℝ)) := by
  have hi := power_succ (Nat.cast_nonneg (α:=ℝ) n) 70
  have hg : ρ ≤ exp (-(1-ρ)) := by simpa using Real.one_sub_le_exp_neg (1-ρ)
  have hh := e_mul (by positivity)
    (e_mul (by positivity) (e_bound (le_refl (4:ℝ))) hi)
    (e_mul (pow_nonneg hr (n^2)) (e_bound hp') (e_pow hr hg (n^2)))
  apply small_growth (by positivity) (Real.exp_le_one_iff.mpr (by simp))
  push_cast at hh ⊢
  rw [show 2 * (2 * ((n:ℝ)^70+1)) = 4*((n:ℝ)^70+1) by ring]
  apply hh.trans
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n),hn]

theorem loss_bound (hn : 10 ≤ (n:ℝ)) (hq : 0 ≤ Q) (hq' : Q+6 ≤ n) :
    3 * Trig.loss Q (n^2) ≤ exp (-(n:ℝ)) * exp ((n:ℝ)^3) := by
  have hv : (n:ℝ)^2+2 ≤ exp ((n:ℝ)^2+2) := e_bound le_rfl
  have hh := e_mul (by positivity) (e_bound (le_refl (3:ℝ)))
    (e_mul (pow_nonneg hq (n^2)) hv (e_pow hq (e_bound le_rfl) (n^2)))
  rw [Trig.loss,← Real.exp_add]
  push_cast at hh ⊢
  apply hh.trans
  rw [Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg (n:ℝ)),hn]

end Hubbard.Weave

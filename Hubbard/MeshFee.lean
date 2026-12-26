module

public import Hubbard.MeshModel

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

theorem exp_of_three (hx : 200 ≤ x) :
    x^57 + ((x^57 * (2*(70*x+1)+1)) + x^57*2) + (4+2*x+3*x^57*x^3) ≤ x^61 := by
  have h : 1 ≤ x := by linarith
  have hp := pow_le_pow_right₀ h (by norm_num : 57 ≤ 60)
  have hq := pow_le_pow_right₀ h (by norm_num : 58 ≤ 60)
  have hr : x ≤ x^60 := by simpa only [pow_one] using pow_le_pow_right₀ h (by norm_num : 1 ≤ 60)
  linarith only [hp,hq,hr,h,mul_le_mul_of_nonneg_right hx (pow_nonneg (zero_le_one.trans h) 60)]

theorem net_size (n : ℕ) : Fintype.card (Net ((model n).m)) = (n^70+1)^2 := by
  simp [model,Line,Net,Fintype.card_prod,sq]

theorem model.fee_bound (hn : 200 ≤ (n:ℝ)) (ha : 1 ≤ a) (ha' : a ≤ n) :
    (model n).fee (n^57) a (exp ((n:ℝ)^3)) ≤ exp ((n:ℝ)^61) := by
  have hv := power_succ (Nat.cast_nonneg (α:=ℝ) n) 70
  have h₀ := e_succ (by positivity) (e_pow (by positivity) hv 2) (by positivity)
  have h₁ := e_mul (by positivity) (e_mul (by positivity)
    (Real.add_one_le_exp ((n:ℝ)^57)) (e_pow (by positivity) h₀ (n^57)))
    (e_pow (by norm_num) (e_bound (le_refl (2:ℝ))) (n^57))
  have h₂ := e_mul (by positivity)
    (e_mul (by positivity) (e_bound (le_refl (4:ℝ))) (e_pow (by linarith : 0 ≤ a) (e_bound ha') 2))
    (e_pow (exp_pos _).le (le_refl (exp ((n:ℝ)^3))) (3*n^57))
  have h := e_mul (by positivity) h₁ h₂
  rw [Mesh.fee,massFactor,overhead,limitCost,card_univ,net_size]
  push_cast at h ⊢
  apply h.trans
  rw [exp_le_exp]
  linarith only [exp_of_three hn]

end Hubbard.Weave

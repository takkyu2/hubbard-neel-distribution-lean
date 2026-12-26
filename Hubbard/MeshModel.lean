module

public import Hubbard.MeshExponents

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

/-- n will be dyadic, of order (log R)^(1/100). -/
def model (n : ℕ) : Mesh := ⟨n^70,n^98,n^2,n^65,n^200⟩

theorem model.eligible (hn : 1 ≤ n) : (model n).r ≤ (model n).m+1 :=
  Nat.le_succ_of_le (Nat.pow_le_pow_right hn (by norm_num : 65 ≤ 70))

theorem half_exp : exp (-1) ≤ 1/2 := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem stop_bound (hn : 10 ≤ (n:ℝ)) :
    exp (-(n:ℝ))^(n^65) * exp ((n:ℝ)^3)^(2*n^57) ≤ 1/2 := by
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
  apply le_trans _ half_exp
  rw [exp_le_exp]
  push_cast
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have h : (n:ℝ)^61 ≤ (n:ℝ)^66 := pow_le_pow_right₀ hn' (by norm_num)
  have h' := one_le_pow₀ hn' (n:=60)
  linarith only [h,h',mul_le_mul_of_nonneg_right hn (pow_nonneg (Nat.cast_nonneg n) 60)]

theorem model.ready (hn : 10 ≤ (n:ℝ)) (hp : 1 ≤ P) (hp' : P ≤ n)
    (hq : 1 ≤ Q) (hq' : Q+6 ≤ n) (hr : 0 < ρ) (hr' : ρ < 1)
    (hv : 80 ≤ (1-ρ)*n) (ha : 1 ≤ a) (ha' : P/(1-ρ) ≤ a) :
    Ready P Q ρ (model n).d (2*((model n).m+1)) a (exp ((n:ℝ)^3)) (exp (-(n:ℝ)))
      (model n).r (n^57) :=
  ⟨⟨hp,hq,hr.le,hr',ha,Real.one_le_exp (by positivity),exp_pos _,
    exp_le_one_iff.mpr (by simp),ha',
    precision (by linarith) (by linarith) hp' hr.le hv,loss_bound hn (by linarith) hq'⟩,
    stop_bound hn⟩

end Hubbard.Weave

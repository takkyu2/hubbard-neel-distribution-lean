module

public import Hubbard.MeshFee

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

def Certified (c σ : ℝ) (n : ℕ) :=
  Calibrated (model n) (n^57) c σ (exp ((n:ℝ)^61)) (exp (-(n:ℝ)))

theorem calibrate (hw : Working c ε σ ρ) : ∀ᶠ n : ℕ in atTop, Certified c σ n := by
  let P := Trig.total σ
  let Q := freeCost ε
  let a := max 1 (P/(1-ρ))
  have hp : 1 ≤ P := total_ge hw.rates.weak
  have hq : 1 ≤ Q := by
    unfold Q freeCost
    linarith only [total_ge hw.rates.pos]
  have hr : 0 < 1-ρ := sub_pos.mpr hw.rates.slow
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : P/(1-ρ) ≤ a := le_max_right _ _
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 200),ht.eventually (eventually_ge_atTop P),
    ht.eventually (eventually_ge_atTop (Q+6)),ht.eventually (eventually_ge_atTop a),
    (ht.const_mul_atTop hr).eventually (eventually_ge_atTop 80),eventually_ge_atTop 1]
    with n hn hp' hq' h₀ hv h₁
  change (200:ℝ) ≤ n at hn
  exact ⟨model.eligible h₁,ε,ρ,a,_,hw,model.ready (by linarith) hp hp' hq hq'
    hw.rates.speed hw.rates.slow hv ha ha',model.fee_bound hn ha h₀⟩

theorem calibrate_all (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop, Certified c σ n := by
  obtain ⟨_,σ,_,hw⟩ := working hc hc'
  exact ⟨σ,hw.rates.weak,calibrate hw⟩

theorem decay_power (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * exp (-(n:ℝ))) atTop (𝓝 0) :=
  (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_natCast_atTop_atTop

theorem half_upper (hn : 2 ≤ n) : (1/2:ℝ)^(n^200) ≤ exp (-(n:ℝ)) := by
  have hg : (1/2:ℝ)^2 ≤ exp (-1) := by
    rw [exp_neg,← one_div,le_div_iff₀ (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have h : 2*n ≤ n^200 := by
    exact (Nat.mul_le_mul_right n hn).trans (by
      rw [← sq];exact Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 200))
  apply (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) h).trans
  rw [pow_mul]
  simpa only [← Real.exp_nat_mul,mul_neg_one] using pow_le_pow_left₀ (by norm_num) hg n

end Hubbard.Weave

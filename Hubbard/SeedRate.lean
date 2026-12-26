module

public import Hubbard.FailureCost

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}
variable {n e S : ℕ} {l : κ → Site L}
open Tile
variable {μ : Measure (Space (Site L))} [IsProbabilityMeasure μ]
  {i k : ℕ}
variable {N : ℕ} {hN : N+3 ≤ L+3} {r : Space (Site L)}
open Seed
variable {v w η : ℝ}

def rate (n : ℕ) := (193/100:ℝ)^n

theorem rate_one (n : ℕ) : 1 ≤ rate n :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 193/100)

theorem ratio_rate {u v c C : ℝ} (hu : 0 < u) (hv : u < v) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, C*u^n ≤ c*v^n := by
  have hv' := hu.trans hv
  have hh := (tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div hu).mpr hv)).const_mul_atTop hc
  filter_upwards [hh.eventually (eventually_ge_atTop C)] with n hn
  rwa [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)] at hn

theorem risk_rates (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 3*rate n ≤ c*((2:ℝ)^n)^2 ∧
      8*rate n ≤ ((2:ℝ)^n*tolerance n^2)/960000000 ∧ n+1 ≤ rate n*2 := by
  filter_upwards [ratio_rate (C:=3) (u:=193/100) (v:=(2:ℝ)^2) (by norm_num)
      (by norm_num) hc,
    ratio_rate (C:=8) (u:=193/100) (v:=2*(99/100:ℝ)^2) (c:=1/960000000)
      (by norm_num) (by norm_num) (by norm_num)] with n h hn
  refine ⟨?_,?_,?_⟩
  · simpa only [rate,← pow_mul,mul_comm (2:ℕ)] using h
  · rw [div_eq_inv_mul]
    simpa only [rate,tolerance,one_div,mul_pow,← pow_mul,mul_comm (2:ℕ)] using hn
  have he := one_add_mul_le_pow (show (-2:ℝ) ≤ 93/100 by norm_num) n
  rw [show (1:ℝ)+93/100 = 193/100 by norm_num] at he
  unfold rate
  linarith only [he,Nat.cast_nonneg (α:=ℝ) n]

theorem prefactor (n : ℕ) :
    ((n:ℝ)+1)*((2:ℝ)^n)^2 ≤ Real.exp (3*n) := by
  have h : (2:ℝ)^n ≤ Real.exp n := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp 1]) n
    rwa [← Real.exp_nat_mul,mul_one] at hh
  apply (mul_le_mul (Real.add_one_le_exp _) (pow_le_pow_left₀ (by positivity) h 2)
    (by positivity) (Real.exp_pos _).le).trans_eq
  rw [sq,← Real.exp_add,← Real.exp_add]
  ring_nf

theorem risk_estimate (h : 8*rate n ≤ ((2:ℝ)^n*tolerance n^2)/960000000)
    (hl : (n:ℝ)+1 ≤ rate n*2) (hn : 1 ≤ (U.card:ℝ)) :
    risk U n ≤ Real.exp (-2*U.card*rate n) := by
  unfold risk probBound
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (prefactor n) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have hr : rate n ≤ U.card*rate n :=
    le_mul_of_one_le_left (zero_le_one.trans (rate_one n)) hn
  linarith only [hr,hl,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) U.card)]

theorem rate_large : Tendsto rate atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 193/100)

theorem total_rate (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ {κ : Type} (U : Finset κ), 0 < U.card →
      Real.exp (-c * weight U (2^n)) + 6*risk U n ≤ Real.exp (-(U.card*rate n)) := by
  filter_upwards [risk_rates hc,rate_large.eventually (eventually_ge_atTop 6)]
    with n hh hr
  intro κ U hU
  have hn : 1 ≤ (U.card:ℝ) := by exact_mod_cast (show 1 ≤ U.card from hU)
  have hx : Real.exp (-c * weight U (2^n)) ≤ Real.exp (-2*U.card*rate n) := by
    rw [Real.exp_le_exp,weight,Nat.cast_pow,Nat.cast_ofNat]
    have hp : 2*rate n ≤ c*((2:ℝ)^n)^2 := by linarith only [hr,hh.1]
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) U.card)]
  have ht : 7 ≤ Real.exp (U.card*rate n) := by
    have h := le_mul_of_one_le_left (zero_le_one.trans (rate_one n)) hn
    linarith only [h,hr,Real.add_one_le_exp ((U.card:ℝ)*rate n)]
  have hy := mul_le_mul_of_nonneg_right ht (Real.exp_pos (-2*U.card*rate n)).le
  rw [← Real.exp_add,show (U.card:ℝ)*rate n + -2*U.card*rate n = -(U.card*rate n) by ring] at hy
  linarith only [hy,hx,risk_estimate hh.2.1 hh.2.2 hn]

def width (v w : ℝ) (k : ℕ) := 8400/(w-v)*tolerance k

theorem width_pos (h : v < w) (k : ℕ) : 0 < width v w k :=
  mul_pos (div_pos (by norm_num) (sub_pos.mpr h)) (tolerance_pos _)

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)

theorem start_scales (h : v < w) :
    ∃ i : ℕ, 480000000 ≤ (↑(2^i:ℕ):ℝ)*tolerance i^2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, v + (9/2)*(2:ℝ)^i/2^n +
        7/width v w k * (300*tolerance k) + 3*(300*tolerance i) ≤ w := by
  obtain ⟨i,hi,h₁⟩ := ((tolerance_rate.eventually (eventually_ge_atTop 480000000)).and
    (tolerance_zero.eventually (gt_mem_nhds (show (0:ℝ) < (w-v)/3600 by linarith)))).exists
  have ht : Tendsto (fun n : ℕ => (9/2)*(2:ℝ)^i/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine ⟨i,hi,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < (w-v)/4 by linarith))] with n hn
  intro k
  have hp := tolerance_pos k
  have hs := sub_pos.mpr h
  rw [show 7/width v w k * (300*tolerance k) = (w-v)/4 by unfold width;field_simp;ring]
  linarith only [h,h₁,hn]

end Signal
end Hubbard

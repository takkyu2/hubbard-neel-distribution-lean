module

public import Hubbard.ScanScales

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}

set_option maxRecDepth 4096

theorem Tall.major_cost (hr : Tall r) :
    20000*major (mesh r) ≤ exp ((mesh r:ℝ)^70/8) := by
  have hn := hr.large.real_one
  have hh := pow_le_pow_right₀ hn (by decide : 1 ≤ 64)
  rw [pow_one] at hh
  have he : 20000 ≤ exp ((mesh r:ℝ)^64) := by
    linarith only [hr.huge,hh,add_one_le_exp ((mesh r:ℝ)^64)]
  have ht : 16*(mesh r:ℝ)^64 ≤ (mesh r:ℝ)^70 := by
    apply le_trans _ (pow_le_pow_right₀ hn (by decide : 65 ≤ 70))
    rw [pow_succ' _ 64]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr.huge]) (by positivity)
  rw [major]
  apply (mul_le_mul_of_nonneg_right he (exp_pos ((mesh r:ℝ)^64)).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [ht]

theorem Resources.fees (g : Resources Q r) (H : ℕ) : Fees (Q.stage H r) := by
  have hr := g.span.tall
  refine ⟨Q.C_pos.le,?_⟩
  have hc : Q.C ≤ major (Scaling.mesh r) :=
    g.clip.upper.trans (exp_le_exp.mpr (pow_le_pow_right₀ hr.large.real_one (by decide)))
  change 10000*(Q.C + major (Scaling.mesh r)) ≤ powR (logEdge r) (1/1000)
  apply le_trans _ (hr.major_cost.trans ?_)
  · linarith only [hc]
  rw [powR,exp_le_exp]
  linarith only [hr.log_floor,logEdge_nn r]

theorem Tall.spread (hr : Tall r) :
    (64*↑(2^r:ℕ):ℝ)^2 ≤ exp (2*logEdge r+(mesh r:ℝ)^70) := by
  have hh : 1000000 ≤ (mesh r:ℝ)^70/4 := hr.quarter
  have he : (64:ℝ)^2 ≤ exp ((mesh r:ℝ)^70) := by
    linarith only [hh,add_one_le_exp ((mesh r:ℝ)^70)]
  rw [exp_add,show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,exp_edge,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem Tall.fine_error (hr : Tall r)
    (hh : 4096*(mesh r:ℝ)^405 ≤ exp ((mesh r:ℝ)^70/8)) :
    (64*↑(2^r:ℕ):ℝ)^2 * exp (-(mesh r:ℝ)^102) ≤ ↑(2^r:ℕ)/(mesh r:ℝ)^405 := by
  have ht : 2*(mesh r:ℝ)^101 ≤ (mesh r:ℝ)^102 := by
    rw [pow_succ' _ 101]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr.huge]) (by positivity)
  have he : 4096*(mesh r:ℝ)^405 * exp (logEdge r)*exp (-(mesh r:ℝ)^102) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (exp_pos (logEdge r)).le)
        (exp_pos (-(mesh r:ℝ)^102)).le).trans
    rw [← exp_add,← exp_add,exp_le_one_iff]
    linarith only [ht,hr.log_ceiling,hr.log_floor,logEdge_nn r]
  rw [exp_edge] at he
  have hn := hr.large.real_one
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) (2^r))]

theorem Tall.escape (hr : Tall r)
    (hh : 4096*(mesh r:ℝ)^405 ≤ exp ((mesh r:ℝ)^70/8)) :
    exp (-((mesh r:ℝ)^70)/8) ≤ 1/(mesh r:ℝ)^405 := by
  rw [neg_div,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by have := hr.large.real_one;positivity)
  linarith only [hh,show 0 ≤ (mesh r:ℝ)^405 by positivity]

theorem small_terms :
    ∀ᶠ r : ℕ in atTop, 4096*(mesh r:ℝ)^405 ≤ exp ((mesh r:ℝ)^70/8) := by
  filter_upwards [exp_mesh 405 4096 (by norm_num : (0:ℝ) < 1/8)] with r hr
  rwa [show (mesh r:ℝ)^70 * (1/8) = (mesh r:ℝ)^70/8 by ring] at hr

end Hubbard.Compass.Scaling

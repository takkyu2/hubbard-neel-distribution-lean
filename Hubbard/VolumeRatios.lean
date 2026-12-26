module

public import Hubbard.FundedStage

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

theorem exponential (p : ℕ) (C : ℝ) (ha : 0 < x) :
    ∀ᶠ r : ℕ in atTop, C*(r:ℝ)^p ≤ powR (logEdge r) x := by
  have ht := mul_pos ha (log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [poly_power p C (one_lt_exp_iff.mpr ht)] with r hr
  rwa [powR,logEdge_eq,mul_left_comm,exp_nat_mul]

theorem exponential_const (C : ℝ) (ha : 0 < x) :
    ∀ᶠ r : ℕ in atTop, C ≤ powR (logEdge r) x := by
  simpa only [pow_zero,mul_one] using exponential 0 C ha

theorem exp_factor (C : ℝ) (ha : 0 < x) :
    ∀ᶠ r : ℕ in atTop, C*((r:ℝ)+1) ≤ powR (logEdge r) x := by
  filter_upwards [exponential 1 (2*|C|) ha,eventually_ge_atTop 1] with r hr h
  have he : (1:ℝ) ≤ r := by exact_mod_cast h
  rw [pow_one] at hr
  linarith only [hr,mul_le_mul_of_nonneg_left he (abs_nonneg C),le_abs_self C,
    mul_le_mul_of_nonneg_right (le_abs_self C) (Nat.cast_nonneg (α:=ℝ) r)]

theorem exp_width (C : ℝ) (hx : 2 < x) :
    ∀ᶠ r : ℕ in atTop, (C*↑(2^r:ℕ))^2 ≤ powR (logEdge r) x := by
  filter_upwards [exponential_const (C^2) (sub_pos.mpr hx)] with r hr
  have hb : powR (logEdge r) 2 = (↑(2^r:ℕ):ℝ)^2 := by
    rw [powR,show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,exp_edge]
  rw [mul_pow,← hb]
  apply (mul_le_mul_of_nonneg_right hr (Cascade.pos _ 2).le).trans_eq
  rw [← powR_add,sub_add_cancel]

theorem scale_ratio (h : (x:ℝ)*r ≤ i) : x*logEdge r ≤ logEdge i := by
  rw [logEdge_eq,logEdge_eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (log_pos (by norm_num)).le

theorem scale_ratio' (h : (i:ℝ) ≤ x*r) : logEdge i ≤ x*logEdge r := by
  rw [logEdge_eq,logEdge_eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (log_pos (by norm_num)).le

theorem mid_low (h : midRank r ≤ i) : 8/100*logEdge r ≤ logEdge i := by
  have hc : (8:ℝ)*r ≤ 100*i := by
    exact_mod_cast (show 8*r ≤ 100*i by unfold midRank at h;omega)
  exact scale_ratio (by linarith only [hc])

theorem mid_high (hr : Tall r) : logEdge (midRank r) ≤ 81/1000*logEdge r := by
  have hc : (1000:ℝ)*midRank r ≤ 81*r := by
    have := hr.enough;have := hr.deep
    exact_mod_cast (show 1000*midRank r ≤ 81*r by unfold midRank;omega)
  exact scale_ratio' (by linarith only [hc])

theorem split_low (h : splitRank r ≤ i) : 94/100*logEdge r ≤ logEdge i := by
  have hc : (94:ℝ)*r ≤ 100*i := by
    exact_mod_cast (show 94*r ≤ 100*i by unfold splitRank at h;omega)
  exact scale_ratio (by linarith only [hc])

theorem split_high (h : i < splitRank r) : logEdge i ≤ 94/100*logEdge r := by
  have hc : (100:ℝ)*i ≤ 94*r := by
    exact_mod_cast (show 100*i ≤ 94*r by unfold splitRank at h;omega)
  exact scale_ratio' (by linarith only [hc])

end Hubbard.Compass.Scaling

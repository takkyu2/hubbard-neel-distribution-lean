module

public import Hubbard.ChildCostPower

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

theorem exp_mesh (p : ℕ) (C : ℝ) (hx : 0 < x) :
    ∀ᶠ r : ℕ in atTop, C*(mesh r:ℝ)^p ≤ exp ((mesh r:ℝ)^70*x) := by
  filter_upwards [tall,mesh_top.eventually (exponential p C hx)] with r hr he
  apply he.trans
  rw [powR,exp_le_exp,mul_comm x]
  apply mul_le_mul_of_nonneg_right _ hx.le
  rw [logEdge_eq]
  apply (mul_le_of_le_one_right (by positivity) (by linarith only [log_two_lt_d9])).trans
  simpa only [pow_one] using pow_le_pow_right₀ hr.large.real_one (by decide : 1 ≤ 70)

theorem Tall.log_floor (hr : Tall r) : 10000*(mesh r:ℝ)^70 ≤ logEdge r := by
  apply le_trans _ (tight hr.two).1
  have hn : (10000:ℝ) ≤ mesh r := by linarith only [hr.huge]
  apply (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (mesh r:ℝ)^70)).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr.large.real_one (by decide)

theorem Tall.quarter (hr : Tall r) : Huge ((mesh r:ℝ)^70/4) := by
  have ht : (mesh r:ℝ) ≤ (mesh r:ℝ)^70 := by
    simpa only [pow_one] using pow_le_pow_right₀ hr.large.real_one (by decide : 1 ≤ 70)
  unfold Huge
  linarith only [ht,hr.huge]

theorem Tall.gap (hr : Tall r) : Middle (logEdge r) ((mesh r:ℝ)^70) :=
  ⟨show 1000000 ≤ (mesh r:ℝ)^70 by linarith only [show 1000000 ≤ (mesh r:ℝ)^70/4
    from hr.quarter],hr.log_floor⟩

theorem Tall.rank_bound (hr : Tall r) : (r:ℝ)+1 ≤ 3*(mesh r:ℝ)^101 := by
  have h : (r:ℝ)/2 ≤ logEdge r := by
    rw [logEdge_eq]
    linarith only [mul_le_mul_of_nonneg_left
      (show 1/2 ≤ log 2 by linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) r)]
  linarith only [h,hr.log_ceiling,one_le_pow₀ hr.large.real_one (n:=101)]

theorem tiny_area :
    ∀ᶠ r : ℕ in atTop, (9*(2:ℝ)^(bridgeRank r))^2 ≤ exp ((mesh r:ℝ)^70/4) := by
  filter_upwards [exp_mesh 340 324 (by norm_num : (0:ℝ) < 1/4)] with r he
  have hh : (2:ℝ)^(bridgeRank r) = (mesh r:ℝ)^170*2 := by
    rw [← Nat.cast_pow (mesh r),mesh_pow,Nat.cast_pow,Nat.cast_ofNat,bridgeRank,pow_succ]
  rw [hh,mul_pow,mul_pow,← pow_mul]
  rw [show (mesh r:ℝ)^70*(1/4) = (mesh r:ℝ)^70/4 by ring] at he
  exact le_trans (le_of_eq (by ring)) he

theorem short_area :
    ∀ᶠ r : ℕ in atTop, (9*(2:ℝ)^(midRank r))^2 ≤ powR (logEdge r) (17/100) := by
  filter_upwards [tall,exponential_const 81 (by norm_num : (0:ℝ) < 8/1000)] with r hr he
  have ht : ((2:ℝ)^(midRank r))^2 ≤ powR (logEdge r) (162/1000) := by
    have h : (2:ℝ)^(midRank r) = exp (logEdge (midRank r)) := by
      rw [exp_edge,Nat.cast_pow,Nat.cast_ofNat]
    rw [h,← exp_nat_mul,powR,exp_le_exp]
    push_cast
    linarith only [mid_high hr]
  rw [mul_pow,show (9:ℝ)^2=81 by norm_num]
  apply (mul_le_mul he ht (sq_nonneg _) (Cascade.pos _ _).le).trans_eq
  rw [← powR_add,show (8:ℝ)/1000+162/1000=17/100 by norm_num]

theorem scans (Q : Design) : ∀ᶠ r : ℕ in atTop, ∀ H, ScanBudget (Q.stage H r) := by
  filter_upwards [tall,tails_ready Q,exp_mesh 0 packing (by norm_num : (0:ℝ)<1),
    tiny_area,short_area,exp_mesh 101 3 (by norm_num : (0:ℝ) < 1/4)]
    with r hr ht hp ha hs hc
  intro H
  rw [pow_zero,mul_one,mul_one] at hp
  rw [show (mesh r:ℝ)^70*(1/4) = (mesh r:ℝ)^70/4 by ring] at hc
  have hl : logEdge (midRank r) ≤ 94/100*logEdge r := by
    linarith only [mid_high hr,logEdge_nn r]
  exact ⟨ht H,hr.gap,hr.quarter,hl,hp,hr.bottom_cost,ha,hs,hr.rank_bound.trans hc⟩

end Hubbard.Compass.Scaling

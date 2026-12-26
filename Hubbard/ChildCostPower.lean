module

public import Hubbard.VolumeReady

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

theorem Tall.huge (hr : Tall r) : (100000000:ℝ) ≤ mesh r := by
  have h : (200:ℝ) ≤ depth r := by exact_mod_cast hr.deep
  linarith only [h,hr.power_cast]

theorem Tall.log_ceiling (hr : Tall r) : logEdge r ≤ (mesh r:ℝ)^101 := by
  have he : 2^101 ≤ (mesh r:ℝ) := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 101 ≤ depth r by have := hr.deep;omega))
    rw [Nat.cast_pow _ 101,Nat.cast_ofNat] at hh
    exact hh
  apply (tight hr.two).2.trans
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (mesh r:ℝ)^100)).trans_eq
    (by rw [← pow_succ'])

theorem mesh_cost (h : (mesh r)^p ≤ 2^j) (hk : k*5 ≤ p*4) :
    (mesh r:ℝ)^k ≤ costAt j := by
  have hn : (1:ℝ) ≤ mesh r := by exact_mod_cast mesh_pos r
  apply (pow_le_pow_iff_left₀ (by positivity) (show 0 ≤ costAt j from (exp_pos _).le)
    (by decide : (5:ℕ) ≠ 0)).mp
  rw [costAt,rpow_fifth,exp_edge,← pow_mul]
  apply (pow_le_pow_right₀ hn hk).trans
  rw [pow_mul]
  have he := (Nat.cast_le (α:=ℝ)).mpr h
  rw [Nat.cast_pow _ p] at he
  exact pow_le_pow_left₀ (by positivity) he _

theorem Tall.bottom_cost (hr : Tall r) :
    16*(mesh r:ℝ)^70 ≤ costAt (lowerRank r) := by
  apply le_trans _ (mesh_cost (p:=98) (k:=71) (mesh_pow r 98).le (by decide))
  rw [pow_succ' _ 70]
  exact mul_le_mul_of_nonneg_right (by linarith only [hr.huge]) (by positivity)

theorem Tall.rising (hr : Tall r) (hj : bridgeRank r ≤ j) :
    2*(3*logEdge r+1) ≤ costAt j := by
  have he : mesh r^170 ≤ 2^j := by
    rw [mesh_pow]
    exact Nat.pow_le_pow_right (by decide) (by unfold bridgeRank at hj;omega)
  apply le_trans _ (mesh_cost (k:=102) he (by decide))
  rw [pow_succ' _ 101]
  linarith only [hr.log_ceiling,one_le_pow₀ hr.large.real_one (n:=101),
    mul_le_mul_of_nonneg_right hr.huge (by positivity : 0 ≤ (mesh r:ℝ)^101)]

theorem tails_ready (Q : Design) : ∀ᶠ r : ℕ in atTop, ∀ H, TailBudget (Q.stage H r) := by
  filter_upwards [tall,volume_ready Q,exp_width 128 (by norm_num : (2:ℝ)<3),
    exponential_const (packing:ℝ) (by norm_num : (0:ℝ)<1/10000)] with r hr hv hw hp
  intro H
  exact ⟨hv H,hp,fun _ h => hr.rising h,hw⟩

end Hubbard.Compass.Scaling

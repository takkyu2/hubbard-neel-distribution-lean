module

public import Hubbard.CanopyPowers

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

def allowance (r : ℕ) : ℝ := 1/(depth r:ℝ)^2

theorem Tall.allowance_pos (hr : Tall r) : 0 < allowance r := by
  have := hr.depth_pos
  unfold allowance;positivity

theorem Tall.allowance_small (hr : Tall r) : allowance r < 1 := by
  have hh : (200:ℝ) ≤ depth r := by exact_mod_cast hr.deep
  have := hr.depth_pos
  rw [allowance,div_lt_iff₀ (by positivity),one_mul]
  exact one_lt_pow₀ (by linarith : (1:ℝ) < depth r) (by decide : (2:ℕ) ≠ 0)

theorem Tall.available (hr : Tall r) : 160000*(depth r:ℝ)^2 ≤ (mesh r:ℝ)^3 := by
  have hh := hr.power_cast
  have hd := hr.depth_pos
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 1000000*(depth r:ℝ)) hh 2
  apply le_trans _ (pow_le_pow_right₀ hr.large.real_one (by decide : (2:ℕ) ≤ 3))
  linarith only [ht,sq_nonneg (depth r:ℝ)]

theorem Tall.center (hr : Tall r) (H : ℕ) :
    centerCost (labels H r) (mesh r^385) (canopyError H r) ≤ allowance r / 4 := by
  rw [centerCost,patchCost,← add_one_mul,add_right_comm,show (5:ℝ)+1=6 by norm_num]
  have hp := hr.canopy_pos H
  have hn := hr.large.real_one
  have hd := hr.depth_pos
  apply (mul_le_mul (center_factor H r) (hr.upper_error H) hp.le (by positivity)).trans
  rw [pow_add,← mul_div_assoc,mul_one,mul_comm 40000,mul_div_mul_left _ _ (by positivity :
    (mesh r:ℝ)^(canopyPower H r) ≠ 0)]
  unfold allowance
  field_simp
  linarith only [hr.available]

theorem Tall.depth_le (hr : Tall r) : (depth r:ℝ) ≤ mesh r :=
  by linarith only [hr.power_cast,hr.depth_pos]

theorem Tall.space (hr : Tall r) : 1 ≤ (mesh r:ℝ)^5 * allowance r := by
  have hp := hr.depth_pos
  rw [allowance,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ hp.le hr.depth_le 2).trans (pow_le_pow_right₀ hr.large.real_one
    (by decide))

theorem Tall.below (hr : Tall r) (hi : depth r ≤ i) :
    slack i ≤ allowance r := by
  have hl : 1 ≤ depth r := by have := hr.deep;omega
  apply (slack_mono hl hi).trans
  have h : (1:ℝ) ≤ depth r := by exact_mod_cast hl
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide : 2 ≤ 120))

theorem Tall.mid_fee (hr : Tall r) (Q : Design) (H : ℕ) :
    fee ((Q.stage H r).child (bridgeRank r)) ≤ 12/(depth r:ℝ)^4 := by
  have ht : 1 ≤ depth r := by have := hr.deep;omega
  have hh : depth r ≤ bridgeRank r := by unfold bridgeRank;omega
  apply (stage_fee Q H r (ht.trans hh)).trans
  simpa only [oscillation,← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (oscillation_mono ht hh) (by norm_num : (0:ℝ) ≤ 12)

theorem Tall.remaining (hr : Tall r) :
    potential (thinRank r) - potential (lowerRank r) ≤ 100/(depth r:ℝ)^3 := by
  have h : (depth r:ℝ) ≤ lowerRank r := by
    exact_mod_cast (show depth r ≤ lowerRank r by unfold lowerRank;omega)
  have := hr.depth_pos
  have h₁ : potential (thinRank r) ≤ 0 := by
    unfold potential
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  change potential (thinRank r) - -100/(lowerRank r:ℝ)^3 ≤ _
  rw [neg_div,sub_neg_eq_add]
  exact (add_le_of_nonpos_left h₁).trans (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (pow_le_pow_left₀ this.le h 3))

theorem Tall.bill (hr : Tall r) (Q : Design) (H : ℕ) :
    allowance r/4 + fee ((Q.stage H r).child (bridgeRank r)) +
      (potential (thinRank r)-potential (lowerRank r)) ≤ allowance r := by
  apply (add_le_add (add_le_add le_rfl (hr.mid_fee Q H)) hr.remaining).trans
  have h : (200:ℝ) ≤ depth r := by exact_mod_cast hr.deep
  have := hr.depth_pos
  unfold allowance
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h this.le,h]

end Hubbard.Compass.Scaling

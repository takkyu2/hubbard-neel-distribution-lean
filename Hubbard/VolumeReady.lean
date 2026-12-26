module

public import Hubbard.PlanCount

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

theorem sensor_area (hj : 2 ≤ j) (hr : j ≤ r) :
    (side (mesh j):ℝ)^2 ≤ (r:ℝ)^340 := by
  rw [side,Nat.cast_pow,← pow_mul]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr ((mesh_le_rank hj).trans hr)) _

theorem sensor_price (Q : Design) :
    ∀ᶠ r : ℕ in atTop, ∀ j, 2 ≤ j → j ≤ r →
      4*(3+4*Q.C*(side (mesh j):ℝ)^2) ≤ halfSmall (logEdge r)*sensorWidth j := by
  filter_upwards [exponential 470 (4*(3+4*Q.C)) (by norm_num : (0:ℝ)<1/20000)] with r he
  intro j hj hr
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hq : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hc := Q.C_pos
  rw [sensorWidth,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_trans _ he
  have hv := mul_le_mul_of_nonneg_left (sensor_area hj hr)
    (by positivity : (0:ℝ) ≤ 4*Q.C)
  have hw : 4*(3+4*Q.C*(side (mesh j):ℝ)^2) ≤ 4*(3+4*Q.C)*(r:ℝ)^340 := by
    linarith only [hv,one_le_pow₀ hq (n:=340)]
  rw [show (470:ℕ)=340+130 by decide,pow_add,← mul_assoc]
  exact mul_le_mul hw (pow_le_pow_left₀ hp.le (Nat.cast_le.mpr hr) 130)
    (by positivity) (by positivity)

theorem volume_ready (Q : Design) :
    ∀ᶠ r : ℕ in atTop, ∀ H, VolumeBudget (Q.stage H r) := by
  filter_upwards [tall,logEdge_top.eventually (eventually_ge_atTop 1000000),
    exp_width 64 (by norm_num : (2:ℝ) < 2+1/1000000),
    exp_width 257 (by norm_num : (2:ℝ) < 2001/1000),
    exponential_const (23^2) (by norm_num : (0:ℝ)<1/10000),
    exp_factor (priceFactor 11) (by norm_num : (0:ℝ)<1/10000),
    sensor_price Q,every_book] with r hr hx hp hs hb hm hc he
  intro H
  have hh := (hr.order H).2.2.2.2.2.2
  refine ⟨hx,hp,hs,fun j hj => mid_low (mem_Icc.mp hj).1,
    fun _ _ hj => split_high hj,fun _ _ hj => split_low hj,hb,?_,?_,he _ rfl hh.le⟩
  · have hf := (Nat.cast_le (α:=ℝ)).mpr (band_card (A:=Q.stage H r) hh.le)
    rw [Nat.cast_add,Nat.cast_one] at hf
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans hm
  intro j hj
  have h : midRank r ≤ j ∧ j ≤ capRank H r := mem_Icc.mp hj
  have := hr.deep
  have := hr.enough
  exact hc j (by unfold midRank at h;omega) (h.2.trans hh.le)

end Hubbard.Compass.Scaling

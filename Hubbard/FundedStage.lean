module

public import Hubbard.SlopeBudget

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

theorem Tall.fraction (hr : Tall r) (hi : i + 3*depth r ≤ r) (hb : b ≤ (mesh r:ℝ)) :
    b*↑(2^i:ℕ)/↑(2^r:ℕ) ≤ allowance r := by
  have h : (2:ℕ)^i * mesh r^3 ≤ 2^r := by
    rw [mesh_pow,← pow_add]
    exact Nat.pow_le_pow_right (by decide) hi
  have he := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_pow (mesh r)] at he
  have hd := hr.depth_pos
  rw [allowance,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm b,mul_assoc]
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_succ' _ 2]
  exact mul_le_mul hb (pow_le_pow_left₀ hd.le hr.depth_le 2) (by positivity) (by positivity)

theorem Tall.top_scale (hr : Tall r) (H : ℕ) : capRank H r + 3*depth r ≤ r := by
  have := hr.enough
  unfold capRank thinRank nearRank
  split <;> omega

theorem Tall.main_scale (hr : Tall r) :
    6 * (↑((2*mesh r)^98:ℕ):ℝ)/↑(2^r:ℕ) ≤ allowance r := by
  rw [mainSide]
  have h := hr.enough
  have h₁ := hr.main
  apply hr.fraction (by omega)
  have he : (200:ℝ) ≤ depth r := by exact_mod_cast hr.deep
  linarith only [he,hr.depth_le]

theorem Tall.resolution (hr : Tall r) :
    2/((↑(2*mesh r:ℕ):ℝ)^100) ≤ allowance r := by
  have hn := hr.large.real_one
  have hh : (1:ℝ) ≤ 2*(mesh r:ℝ) := by linarith only [hn]
  have hd := hr.depth_pos
  rw [allowance,Nat.cast_mul,Nat.cast_ofNat,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  apply le_trans _ (pow_le_pow_right₀ hh (by decide : 2 ≤ 100))
  linarith only [pow_le_pow_left₀ hd.le hr.depth_le 2,sq_nonneg (mesh r:ℝ)]

theorem Tall.osc (hr : Tall r) : oscillation r ≤ allowance r := by
  have ht : (1:ℝ) ≤ depth r := by
    exact_mod_cast (show 1 ≤ depth r by have := hr.deep;omega)
  have hl : (depth r:ℝ) ≤ r := by
    exact_mod_cast (show depth r ≤ r by have := hr.enough;omega)
  exact one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ ht (by decide : 2 ≤ 4)).trans (pow_le_pow_left₀ (by positivity) hl 4))

theorem Resources.promotion (g : Resources Q r) (hH : Enough H) (hr : H < r)
    (hl : 128*2^r ≤ L+3) :
    Promotion L (Q.rule H r) ((Q.stage H r).child (capRank H r)) (2^r) (capRank H r)
      Q.C Q.m Q.h (Q.sigma H r) (Q.delta H r)
      (Q.base H (mainRank r)-slack (mainRank r)) (allowance r) := by
  have ht := g.span.tall
  have ho := ht.order H
  have he := g.delta hH hr
  have hh := g.span.length hH ho.1
  change 2*Q.m ≤ Q.base H (mainRank r)-slack (mainRank r) at hh
  refine ⟨pow_pos (Nat.mul_pos (by decide) (mesh_pos r)) _,?_,by omega,?_,ht.links Q H,Q.C_pos.le,
    ht.allowance_pos.le,ht.allowance_small,Q.precision H r,Q.improve H r,
    by linarith only [hh,Q.pos],?_,ht.fraction (ht.top_scale H) g.mesh,ht.osc,he,
    g.span.promote_length hH hr,Q.reward H r,?_⟩
  · change (2*Scaling.mesh r)^98 ≤ 2^r
    rw [mainSide]
    exact Nat.pow_le_pow_right (by decide) ht.lt.le
  · exact Nat.pow_le_pow_right (by decide) ho.2.2.2.2.2.2.le
  · rw [← Nat.cast_pow]
    apply (add_le_add_left ht.main_scale _).trans
    linarith only [he,mul_pos Q.C_pos ht.allowance_pos]
  exact (g.span.accurate r (by omega)).spread hH hr

theorem Resources.funded (g : Resources Q r) (hH : Enough H) (hr : H < r)
    (hl : 128*2^r ≤ L+3) :
    Funded (Q.stage H r) L (Q.funds H r) := by
  have ht := g.span.tall
  have he := g.input hH hr
  have ho : 0 ≤ oscillation r := by unfold oscillation;positivity
  exact ⟨ht.geometry Q H hl,Q.cap,g.clip,g.model,g.span.upper hH hl,g.span.root hH,ht.center H,
    div_le_self ht.allowance_pos.le (by norm_num),add_le_add_left (ht.bill Q H) _,
    he.trans (Q.sigma_small H r),he,ht.seed Q H,le_rfl,fun _ hj _ => g.span.length hH hj,
    ht.resolution,ho,g.promotion hH hr hl⟩

end Hubbard.Compass.Scaling

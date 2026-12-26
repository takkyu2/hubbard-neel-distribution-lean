module

public import Hubbard.BoundarySlack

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

def chargeSize (Q : Design) := 8*(129*Q.C+1)

theorem Design.charge_one (Q : Design) : 1 ≤ chargeSize Q := by
  unfold chargeSize
  linarith only [Q.C_pos]

theorem Design.palette_pos (Q : Design) (H r : ℕ) :
    0 < ((palette (Q.stage H r)).card:ℝ) := by
  obtain ⟨p,hp⟩ := Q.cover.live
  exact_mod_cast card_pos.mpr (show (palette (Q.stage H r)).Nonempty from
    ⟨p,mem_union_left _ hp⟩)

theorem Tall.fourth (hr : Tall r) : (r:ℝ)^4 ≤ 81*(mesh r:ℝ)^404 := by
  have h : (r:ℝ) ≤ 3*(mesh r:ℝ)^101 := by linarith only [hr.rank_bound]
  apply (pow_le_pow_left₀ (by positivity) h 4).trans
  rw [mul_pow,← pow_mul]
  norm_num

theorem signal_strength (Q : Design) :
    ∀ᶠ r : ℕ in atTop, ∀ H, chargeSize Q/(mesh r:ℝ)^405 ≤ (Q.stage H r).level := by
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp mesh_top
  filter_upwards [tall,hn.eventually
    (eventually_ge_atTop (chargeSize Q * 81 * (256*(2*Q.F.card))))] with r hr hc
  intro H
  have hp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by have := hr.two;omega)
  have h₁ := Q.palette_pos H r
  have h₂ := hr.large.real_one
  have h₃ := Q.charge_one
  have ht : ((palette (Q.stage H r)).card:ℝ) ≤ 2*Q.F.card := by
    have h := (Nat.cast_le (α:=ℝ)).mpr (palette_card (Q.stage H r))
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    exact h
  change chargeSize Q/(mesh r:ℝ)^405 ≤ 1/(r:ℝ)^4 / (256*(palette (Q.stage H r)).card)
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he := mul_le_mul hr.fourth (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 256)) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left he (zero_le_one.trans h₃)).trans
  rw [pow_succ' _ 404]
  change chargeSize Q * 81 * (256*(2*Q.F.card)) ≤ (mesh r:ℝ) at hc
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (mesh r:ℝ)^404)]

end Hubbard.Compass.Scaling

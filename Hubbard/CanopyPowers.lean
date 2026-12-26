module

public import Hubbard.CanopyError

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

def canopyPower (H r : ℕ) := if thinRank r ≤ H then 6000 else 385

theorem Tall.thick (hr : Tall r) : mesh r^100 ≤ thinRank r := by
  have := rank_low hr.two
  have := hr.stretch
  omega

theorem Tall.depth_pos (hr : Tall r) : 0 < (depth r:ℝ) := by
  exact_mod_cast (show 0 < depth r by have := hr.deep;omega)

theorem Tall.power_cast (hr : Tall r) : 1000000*(depth r:ℝ) ≤ mesh r := by
  exact_mod_cast hr.power

theorem Tall.canopy_le (hr : Tall r) (hk : k+4 ≤ 100*p)
    (hc : c ≤ (mesh r:ℝ)) :
    c*(1/(thinRank r:ℝ)^p) ≤ 1/(mesh r:ℝ)^(k+3) := by
  have hu : 0 < (thinRank r:ℝ) := by exact_mod_cast hr.fine
  have hn := hr.large.real_one
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₁ : (mesh r:ℝ)^100 ≤ thinRank r := by exact_mod_cast hr.thick
  apply (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (mesh r:ℝ)^(k+3))).trans
  rw [← pow_succ']
  apply (pow_le_pow_right₀ hn (show k+3+1 ≤ 100*p by omega)).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h₁ _

theorem Tall.upper_error (hr : Tall r) (H : ℕ) :
    canopyError H r ≤ 1/(mesh r:ℝ)^(canopyPower H r+3) := by
  unfold canopyError canopyPower
  split
  · apply hr.canopy_le (p:=120) (by decide)
    have hh : (200:ℝ) ≤ depth r := by exact_mod_cast hr.deep
    linarith only [hr.power_cast,hh]
  exact hr.canopy_le (p:=4) (by decide) hr.power_cast

def labels (H r : ℕ) := (64*2^(r-capRank H r))^2

theorem labels_bound (H r : ℕ) : labels H r ≤ 4096*mesh r^(canopyPower H r) := by
  rw [labels,mul_pow,← pow_mul,mesh_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  unfold capRank canopyPower
  split <;> simp only [thinRank,nearRank] <;> omega

theorem rounds_bound (H r : ℕ) :
    mesh r^385 ≤ mesh r^(canopyPower H r) := by
  apply Nat.pow_le_pow_right (mesh_pos _)
  unfold canopyPower
  split <;> decide

theorem center_factor (H r : ℕ) :
    6+4*((↑(labels H r+mesh r^385+labels H r):ℝ)) ≤
      40000*(mesh r:ℝ)^(canopyPower H r) := by
  have he := (Nat.cast_le (α:=ℝ)).mpr (labels_bound H r)
  have hf := (Nat.cast_le (α:=ℝ)).mpr (rounds_bound H r)
  have hg : (1:ℝ) ≤ (mesh r:ℝ)^(canopyPower H r) :=
    one_le_pow₀ (by exact_mod_cast mesh_pos r)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he hf ⊢
  linarith only [he,hf,hg]

end Hubbard.Compass.Scaling

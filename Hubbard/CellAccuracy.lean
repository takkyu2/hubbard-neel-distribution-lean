module

public import Hubbard.ScaleRules

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}


theorem extra_power (C : ℝ) (hc : 0 < c) (hp : p < k) :
    ∀ᶠ j : ℕ in atTop, C*(j:ℝ)^p ≤ c*(j:ℝ)^k := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc
  filter_upwards [ht.eventually (eventually_ge_atTop C),eventually_ge_atTop 1] with j hj he
  have hn : (1:ℝ) ≤ j := by exact_mod_cast he
  apply (mul_le_mul_of_nonneg_right hj (pow_nonneg (Nat.cast_nonneg (α:=ℝ) j) p)).trans
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hp) hc.le

theorem extra_inverse (C : ℝ) (hc : 0 < c) (hp : p < k) :
    ∀ᶠ j : ℕ in atTop, C/(j:ℝ)^k ≤ c/(j:ℝ)^p := by
  filter_upwards [extra_power C hc hp,eventually_ge_atTop 1] with j hj he
  have hn : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hj

theorem inverse_limit (C : ℝ) (hc : 0 < c) (hp : 0 < k) :
    ∀ᶠ j : ℕ in atTop, C/(j:ℝ)^k ≤ c := by
  simpa only [pow_zero,div_one] using extra_inverse C hc hp

theorem slack_le (hj : 1 ≤ j) : slack j ≤ oscillation j := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h (by decide : 4 ≤ 120))

theorem slack_pos (hj : 1 ≤ j) : 0 < slack j := by
  have : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  unfold slack;positivity

theorem slack_mono (hi : 1 ≤ i) (hj : i ≤ j) : slack j ≤ slack i := by
  have : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) 120)

structure Accurate (Q : Design) (j : ℕ) : Prop where
  tall : Tall j
  coarse : oscillation j ≤ Q.t/(j:ℝ)
  scale : (2*(3/Q.m)+2)*sensorWidth j ≤ slack j

theorem accurate (Q : Design) : ∀ᶠ j : ℕ in atTop, Accurate Q j := by
  filter_upwards [tall,extra_inverse 1 Q.error (by decide : 1 < 4),
    extra_inverse (2*(3/Q.m)+2) zero_lt_one (by decide : 120 < 130)] with j hj hg hs
  rw [pow_one] at hg
  exact ⟨hj,hg,by rw [sensorWidth,← mul_div_assoc,mul_one];exact hs⟩

theorem Accurate.pos (g : Accurate Q j) : 1 ≤ j := by have := g.tall.two;omega

theorem Accurate.osc (g : Accurate Q j) (hH : Enough H) : oscillation j ≤ Q.amp H j := by
  have ht : 0 < (j:ℝ) := by exact_mod_cast g.pos
  apply g.coarse.trans
  rw [div_le_iff₀ ht,mul_comm]
  exact amplitude_floor Q.pos Q.unit Q.error hH g.pos

theorem Accurate.pad (g : Accurate Q j) (hH : Enough H) : slack j ≤ Q.amp H j :=
  (slack_le g.pos).trans (g.osc hH)

theorem Accurate.gap (g : Accurate Q j) (hH : Enough H) :
    slack j ≤ Q.h/1000000 :=
  (g.pad hH).trans ((Q.amp_le H j).trans Q.tiny)

end Hubbard.Compass.Scaling

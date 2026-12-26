module

public import Hubbard.ScaleSelection

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}

/-- Dyadic mesh index. The shift by one binary digit absorbs log 2. -/
def depth (r : ℕ) := (Nat.log 2 r - 1)/100
def mesh (r : ℕ) := 2^depth r

theorem depth_mono : Monotone depth := by
  intro i j hij
  have hh := Nat.log_mono_right (b:=2) hij
  unfold depth
  omega

theorem mesh_mono : Monotone mesh :=
  fun _ _ hij => Nat.pow_le_pow_right (by decide) (depth_mono hij)

theorem depth_top : Tendsto depth atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (2^(100*n+1))] with j hj
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hj
  unfold depth
  omega

theorem mesh_top : Tendsto mesh atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp depth_top

theorem mesh_pos (r : ℕ) : 0 < mesh r := by unfold mesh;positivity

theorem mesh_pow (r i : ℕ) : mesh r ^ i = 2^(i*depth r) := by
  rw [mesh,← pow_mul,mul_comm]

theorem mesh_close (hi : i ≤ r) (hr : r ≤ 2*i) :
    mesh r = mesh i ∨ mesh r = 2*mesh i := by
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
  have he : Nat.log 2 r ≤ Nat.log 2 i + 1 := by
    by_cases hz : r = 0
    · simp [hz]
    have ht : r < 2^(Nat.log 2 i+1+1) := by rw [pow_succ];omega
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hz ht)
  have hm := depth_mono hi
  have h₁ : depth r ≤ depth i + 1 := by unfold depth;omega
  rcases (show depth r = depth i ∨ depth r = depth i + 1 by omega) with h|h
  · exact Or.inl (by rw [mesh,mesh,h])
  exact Or.inr (by rw [mesh,mesh,h,pow_succ,mul_comm])

theorem rank_low (hr : 2 ≤ r) : 2*mesh r^100 ≤ r := by
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^1 ≤ r by simpa)
  rw [mesh_pow,mul_comm,← pow_succ]
  apply Nat.pow_le_of_le_log (by omega)
  unfold depth
  omega

theorem rank_high (r : ℕ) : r < 2^101*mesh r^100 := by
  rw [mesh_pow,← pow_add]
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold depth
  omega

theorem tight (hr : 2 ≤ r) : TightLog (mesh r) (logEdge r) := by
  rw [logEdge_eq]
  have h₁ : 2*(mesh r:ℝ)^100 ≤ r := by exact_mod_cast rank_low hr
  have h₂ := Nat.cast_lt (α:=ℝ) |>.mpr (rank_high r)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₂
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_left
      (show 1/2 ≤ log 2 by linarith only [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) r)]
  exact (mul_le_of_le_one_right (by positivity) (by linarith only [log_two_lt_d9])).trans h₂.le

end Hubbard.Compass.Scaling

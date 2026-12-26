module

public import Hubbard.MeshBand

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}

def allowance (j : ℕ) := exp ((j:ℝ)^61)
def major (n : ℕ) := exp ((n:ℝ)^64)

theorem Between.tags (hj : Between n j) : ((model j).r:ℝ) ≤ exp (130*n) := by
  have hg : (j:ℝ) ≤ 2*n := by exact_mod_cast hj.2
  simp only [model,Nat.cast_pow]
  apply (e_pow (Nat.cast_nonneg _) (e_bound hg) 65).trans
  rw [exp_le_exp]
  norm_num
  <;> linarith

theorem Between.strips (hj : Between n j) (hk : Between n k) :
    (2:ℝ)*↑(max (model j).m (model k).m) + (1:ℝ) ≤ exp (140*n+3) := by
  have hv : (max j k:ℕ) ≤ 2*n := max_le hj.2 hk.2
  have hh : ((max j k:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hv
  have h₀ := e_pow (by positivity) (e_bound hh) 70
  have hg := e_succ (by positivity) (e_mul (by positivity)
    (e_bound (le_refl (2:ℝ))) h₀) (by positivity)
  have hm : max (model j).m (model k).m = (max j k)^70 := by
    change max (j^70) (k^70) = _
    rcases le_total j k with h|h
    · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_left h 70)]
    rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_left h 70)]
  rw [hm,Nat.cast_pow]
  apply hg.trans
  rw [exp_le_exp]
  norm_num
  <;> linarith

theorem Large.spare (h : Large n) :
    400*(n:ℝ)+3+2*(n:ℝ)^62 ≤ (n:ℝ)^63 := by
  have hv := pow_le_pow_right₀ h.real_one (by norm_num : 2 ≤ 62)
  have hs := mul_le_mul_of_nonneg_right h.real (pow_nonneg (Nat.cast_nonneg n) 62)
  nlinarith only [h.real,hv,hs]

theorem Between.cost (hj : Between n j) (h : Large n) :
    ((model j).r:ℝ) * allowance j ≤ exp ((n:ℝ)^63) := by
  have ha : _ ≤ (n:ℝ)^62 := hj.real_pow h (by norm_num : 61 ≤ 200)
  refine (e_mul (exp_pos _).le hj.tags (exp_le_exp.mpr ha)).trans ?_
  rw [exp_le_exp]
  linarith only [h.spare,pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 62,h.real]

theorem Between.transfer (hj : Between n j) (hk : Between n k) (h : Large n) :
    (model j).transfer (model k) (allowance j) (allowance k) ≤ exp ((n:ℝ)^63) := by
  have ha : _ ≤ (n:ℝ)^62 := hj.real_pow h (by norm_num : 61 ≤ 200)
  have hb : _ ≤ (n:ℝ)^62 := hk.real_pow h (by norm_num : 61 ≤ 200)
  have hc := e_mul (exp_pos _).le
    (e_mul (exp_pos _).le (hj.strips hk) (exp_le_exp.mpr ha)) (exp_le_exp.mpr hb)
  have hh := e_mul (by positivity) hj.tags (e_mul (by positivity) hk.tags hc)
  refine hh.trans (exp_le_exp.mpr ?_)
  linarith only [h.spare]

end Hubbard.Weave

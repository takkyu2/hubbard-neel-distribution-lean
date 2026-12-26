module

public import Hubbard.MeshCalibration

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

def Large (n : ℕ) := 2^200 ≤ n

def Between (n j : ℕ) := n ≤ j ∧ j ≤ 2*n

theorem Large.hundred (h : Large n) : 200 ≤ n := (by norm_num : 200 ≤ (2:ℕ)^200).trans h

theorem Large.one (h : Large n) : 1 ≤ n := le_trans (by norm_num) h.hundred

theorem Large.real (h : Large n) : (200:ℝ) ≤ n := by exact_mod_cast h.hundred

theorem Large.real_one (h : Large n) : (1:ℝ) ≤ n := by exact_mod_cast h.one

theorem Between.power (hj : Between n j) (h : Large n) (hk : k ≤ 200) :
    j^k ≤ n^(k+1) := by
  apply (Nat.pow_le_pow_left hj.2 k).trans
  rw [mul_pow,pow_succ']
  exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) hk).trans h)

theorem Between.real_pow (hj : Between n j) (h : Large n) (hk : k ≤ 200) :
    (j:ℝ)^k ≤ (n:ℝ)^(k+1) := by exact_mod_cast hj.power h hk

theorem Between.large (hj : Between n j) (h : Large n) : Large j := le_trans h hj.1

theorem Between.width (hj : Between n j) (h : Large n) :
    (model j).width ≤ 2*n^169 := by
  have hh := hj.power h (by norm_num : 168 ≤ 200)
  have hv := Nat.pow_le_pow_right (hj.large h).one (by norm_num : 98 ≤ 168)
  change (j^70+1)*j^98 ≤ _
  rw [Nat.succ_mul,← pow_add]
  exact (Nat.add_le_add hh (hv.trans hh)).trans_eq (two_mul _).symm

theorem Between.into (hj : Between n j) (hk : Between n k) (h : Large n) :
    (model j).into (model k) := by
  have hh := hj.power h (by norm_num : 163 ≤ 200)
  have hv := Nat.pow_le_pow_right h.one (by norm_num : 164 ≤ 168)
  have hx := Nat.pow_le_pow_left hk.1 168
  change j^65*j^98 ≤ (k^70+1)*k^98
  rw [Nat.succ_mul,← pow_add,← pow_add]
  exact hh.trans (hv.trans (hx.trans (Nat.le_add_right _ _)))

def reach (n : ℕ) := (2*n)^98+1
def pathSize (n : ℕ) := 32 * reach n + 1
def side (n : ℕ) := n^170
def density (n : ℕ) := 1/((n:ℝ)^98)^2

theorem Large.paths (h : Large n) : pathSize n ≤ n^99 := by
  have ha : 32*2^98+33 ≤ n := le_trans (by norm_num) h
  have hb : 1 ≤ n^98 := Nat.one_le_pow _ _ h.one
  unfold pathSize reach
  rw [mul_pow,show n^99 = n*n^98 by ring]
  nlinarith only [Nat.mul_le_mul_right (n^98) ha,hb]

theorem Large.reach_le (h : Large n) : reach n ≤ n^99 := by
  exact le_trans (show reach n ≤ pathSize n by unfold pathSize;omega) h.paths

end Hubbard.Weave

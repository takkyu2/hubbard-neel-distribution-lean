module

public import Hubbard.ElectronicMesh
public import Hubbard.ExponentMargins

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
open Cascade
variable {B : ℕ}

def tinyδ : ℝ := 1/1000000

theorem tiny_pos : 0 < tinyδ := by norm_num [tinyδ]

theorem tiny_le : tinyδ ≤ 1/1000 := by norm_num [tinyδ]

theorem Large.million (h : Large n) : 1000000 ≤ (n:ℝ) := by
  exact_mod_cast (by norm_num : 1000000 ≤ (2:ℕ)^200).trans h

theorem Large.accept (h : Large n) : 1 ≤ tinyδ*n := by
  unfold tinyδ
  linarith [h.million]

theorem logSize.huge (hx : logSize n x) (h : Large n) : Huge x :=
  h.million.trans (le_trans (by
    simpa only [pow_one] using pow_le_pow_right₀ h.real_one (by norm_num : 1 ≤ 100)) hx.1)

theorem logSize.scalar (hx : logSize n x) (h : Large n) :
    Cap x (exp (71*tinyδ*x)) (1/10000) :=
  (generated x (71*tinyδ)).relax (hx.huge h).nn (by norm_num [tinyδ])

theorem logSize.major (hx : logSize n x) (h : Large n) :
    Cap x (Weave.major n) (1/1000000) := by
  have hl := pow_le_pow_right₀ h.real_one (by norm_num : 65 ≤ 100)
  have ht := mul_le_mul_of_nonneg_right h.million (pow_nonneg (Nat.cast_nonneg n) 64)
  rw [← pow_succ',show 64+1 = 65 from rfl] at ht
  refine ⟨(exp_pos _).le,exp_le_exp.mpr ?_⟩
  linarith only [ht,hl,hx.1]

theorem Large.pow_major (h : Large n) (hk : k ≤ 1000000) : (n:ℝ)^k ≤ major n := by
  apply (e_pow (Nat.cast_nonneg _) (e_bound le_rfl) _).trans
  rw [major,exp_le_exp]
  have h₁ : (k:ℝ) ≤ n := le_trans (by exact_mod_cast hk) h.million
  refine le_trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) ?_
  rw [← sq]
  exact pow_le_pow_right₀ h.real_one (by norm_num)

def contact (n B : ℕ) := (((side n)^2*B:ℕ):ℝ)

theorem logSize.contact (hx : logSize n x) (h : Large n) (hb : B ≤ n) :
    Cap x (Weave.contact n B) (1/1000000) := by
  refine ⟨Nat.cast_nonneg _,le_trans ?_ (hx.major h).2⟩
  apply le_trans _ (h.pow_major (by norm_num : 341 ≤ 1000000))
  rw [Weave.contact,side,← pow_mul]
  push_cast
  rw [show (n:ℝ)^341 = (n:ℝ)^340 * n from pow_succ _ 340]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)

end Hubbard.Weave

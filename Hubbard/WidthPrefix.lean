module

public import Hubbard.PowerExpense

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
variable {X ι κ : Type} [Fintype ι] {q : ι → ℝ} {i j : ℕ}

/-- Logarithmic threshold on squared flag width. -/
def floorExp (i : ℕ) : ℝ := (16/100)*(7-(i:ℝ))

def trialExp (i : ℕ) : ℝ := if i = 0 then 105/100 else floorExp i

def stepH (x : ℝ) (i : ℕ) := powR x (-trialExp i)

theorem trialExp_le (i : ℕ) : trialExp i ≤ floorExp i := by
  by_cases h : i = 0
  · norm_num [h,trialExp,floorExp]
  simp [trialExp,h]

theorem trialExp_range (hi : i ≤ 6) : 16/100 ≤ trialExp i ∧ trialExp i ≤ 105/100 := by
  by_cases h : i = 0
  · norm_num [trialExp,h]
  have hl : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hu : (i:ℝ) ≤ 6 := by exact_mod_cast hi
  simp only [trialExp,h,ite_false,floorExp]
  constructor <;> linarith

theorem trialExp_next (i : ℕ) : trialExp (i+1) + 16/100 = floorExp i := by
  simp [trialExp,floorExp];ring

theorem Huge.trial (hx : Huge x) (i : ℕ) (hi : i ≤ 6) : Admissible x (stepH x i) := by
  obtain ⟨hl,hu⟩ := trialExp_range hi
  unfold Admissible stepH powR
  rw [exp_le_exp,exp_le_exp]
  constructor <;> nlinarith [hx.nn]

def prefixSet (x : ℝ) (q : ι → ℝ) (i : ℕ) : Finset ι :=
  univ.filter fun z => powR x (floorExp i) ≤ q z

theorem prefix_mem {z : ι} : z ∈ prefixSet x q i ↔ powR x (floorExp i) ≤ q z :=
  by simp [prefixSet]

theorem prefix_step (hx : Huge x) (q : ι → ℝ) (i : ℕ) :
    prefixSet x q i ⊆ prefixSet x q (i+1) := by
  intro z hz
  refine prefix_mem.mpr ((powR_mono hx.nn ?_).trans (prefix_mem.mp hz))
  unfold floorExp
  push_cast
  linarith

theorem prefix_full (hw : ∀ z, powR x (16/100) ≤ q z) : prefixSet x q 6 = univ := by
  apply eq_univ_of_forall
  intro z
  rw [prefix_mem,show floorExp 6 = 16/100 by norm_num [floorExp]]
  exact hw z

theorem prefix_lower (hx : Huge x) {z : ι} (hz : z ∈ prefixSet x q i) :
    powR x (trialExp i) ≤ q z :=
  (powR_mono hx.nn (trialExp_le i)).trans (prefix_mem.mp hz)

theorem prefix_upper [DecidableEq ι] {z : ι} (hz : z ∈ prefixSet x q (i+1) \ prefixSet x q i) :
    q z ≤ powR x (trialExp (i+1)+16/100) := by
  rw [trialExp_next]
  exact le_of_not_ge (mt prefix_mem.mpr (Finset.mem_sdiff.mp hz).2)

end Hubbard.Cascade

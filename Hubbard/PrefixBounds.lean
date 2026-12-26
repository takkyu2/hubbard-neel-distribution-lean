module

public import Hubbard.WidthPrefix

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
variable {X ι κ : Type} [Fintype ι] {q : ι → ℝ} {i j : ℕ}
variable {ν : Measure (Space X)} {l : ι → Space X → ℝ} {Y : ι → Finset X}
    {M : ι → Finset κ} {v : ι → ℝ}

def Flashes (ν : Measure (Space X)) (l : ι → Space X → ℝ) (x k : ℝ) :=
  Bulk x k (∑ i, chance ν l i) (812/1000)

theorem Flashes.weighted (hf : Flashes ν l x k) (hk : 0 ≤ k) (T : Finset ι)
    {f : ι → ℝ} (hw : ∀ z ∈ T, f z ≤ powR x a) :
    Bulk x k (∑ z ∈ T, f z * chance ν l z) (812/1000+a) := by
  have hv : Bulk x k (∑ z ∈ T, chance ν l z) (812/1000) :=
    le_trans (sum_le_univ_sum_of_nonneg fun i => chance_nn _ _ i) hf
  apply le_trans _ (show powR x a * (∑ z ∈ T, chance ν l z) ≤ _ from hv.left (generated x a) hk)
  rw [mul_sum]
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hw z hz) (chance_nn _ _ _)

theorem Flashes.rate (hf : Flashes ν l x k) (hx : Huge x) (hk : 0 ≤ k)
    (hv : ∀ z, (Y z).card * v z^2 * q z ≤ powR x (1/1000)) (i : ℕ) :
    Bulk x k (Readout.rate ν Y v l (prefixSet x q i)) (813/1000-trialExp i) := by
  rw [show 813/1000-trialExp i = 812/1000 + (1/1000 + -trialExp i) by ring]
  apply hf.weighted hk
  intro z hz
  rw [powR_add,powR_neg,← div_eq_mul_inv,le_div_iff₀ (pos _ _)]
  exact (mul_le_mul_of_nonneg_left (prefix_lower hx hz) (by positivity)).trans (hv z)

theorem Flashes.volume [DecidableEq ι] (hf : Flashes ν l x k) (hx : Huge x) (hk : 0 ≤ k)
    (hm : ∀ z, q z < powR x (floorExp 0) → (M z).card ≤ powR x (1/1000) * q z) (i : ℕ) :
    Bulk x k (Readout.volume ν M l (prefixSet x q (i+1) \ prefixSet x q i))
      (98/100+trialExp (i+1)) := by
  apply Bulk.relax (a:=812/1000+(1/1000+(trialExp (i+1)+16/100))) _ hx.nn hk (by linarith)
  apply hf.weighted hk
  intro z hz
  rw [powR_add]
  have h₀ : q z < powR x (floorExp 0) := by
    refine lt_of_lt_of_le (lt_of_not_ge (mt prefix_mem.mpr (Finset.mem_sdiff.mp hz).2))
      (powR_mono hx.nn ?_)
    unfold floorExp
    push_cast
    linarith [(Nat.cast_nonneg (α:=ℝ) i)]
  exact (hm z h₀).trans (mul_le_mul_of_nonneg_left (prefix_upper hz) (pos _ _).le)

end Hubbard.Cascade

module

public import Hubbard.TiltThreshold
public import Hubbard.WeightedFlags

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
open IMS.Frame
variable {score : ι → Space X → ℝ} {r : Space X} {T : Finset ι}
variable [Fintype X] [IsProbabilityMeasure ν] {E : ι → Set (Space X)}
variable [DecidableEq ι]
variable {μ : Measure (Space X)} {w : ι → ℝ}

/-- The set T contains intermediate widths. Its complement contains coarse decisions. -/
structure Decisions (μ : Measure (Space X)) (x k : ℝ) (T : Finset ι) (w : ι → ℝ)
    (score : ι → Space X → ℝ) (E : ι → Set (Space X)) : Prop where
  huge : Huge x
  parents : 1 ≤ k
  lower : ∀ i ∈ T, 8/100*x ≤ w i
  upper : ∀ i ∈ T, w i ≤ 94/100*x
  smooth : ∀ i, Continuous (score i)
  nn : ∀ i r, 0 ≤ score i r
  success : ∀ i ∈ T, ∀ r, r ∉ E i → score i r = 0
  total : Bulk x k (Fintype.card ι) 3
  levels : ((T.image w).card:ℝ) ≤ powR x (1/10000)
  failure : ∀ y ∈ T.image w, ScaleTail μ (T.filter (fun i => w i = y)) E x k y

def coarse (T : Finset ι) (score : ι → Space X → ℝ) (r : Space X) :=
  ∑ i ∈ univ \ T, score i r

def weights (w : ι → ℝ) (i : ι) := powR (w i) (81/100)

omit [Fintype X] in
theorem Decisions.penalty (h : Decisions μ x k T w score E) :
    Continuous (coarse T score) ∧ ∀ r, 0 ≤ coarse T score r :=
  ⟨continuous_finsetSum _ fun j _ => h.smooth j,
    fun _ => sum_nonneg fun j _ => h.nn j _⟩

omit [Fintype X] [DecidableEq ι] in
theorem Decisions.meas (h : Decisions μ x k T w score E) (i : ι) (hi : i ∈ T) :
    MeasurableSet (E i) :=
  (h.failure _ (mem_image_of_mem _ hi)).2.2.2.1 _ (mem_filter.mpr ⟨hi,rfl⟩)

omit [Fintype X] [DecidableEq ι] in
theorem Decisions.count (h : Decisions μ x k T w score E) (I : Finset ι) :
    Bulk x k I.card 3 :=
  le_trans (Nat.cast_le.mpr (card_le_univ I)) h.total

omit [Fintype X] [DecidableEq ι] in
theorem Decisions.mass (h : Decisions μ x k T w score E) :
    Bulk x k (∑ j ∈ T, weights w j) 4 := by
  have ht : ∀ i ∈ T, weights w i ≤ powR x 1 := by
    intro i hi
    rw [weights,powR,powR,exp_le_exp]
    linarith [h.upper i hi,h.huge.nn]
  have hs := sum_le_card_nsmul T _ _ ht
  rw [nsmul_eq_mul] at hs
  exact hs.trans (show T.card * powR x 1 ≤ _ from
    ((h.count T).mul (generated x 1) (zero_le_one.trans h.parents)).relax h.huge.nn
      (zero_le_one.trans h.parents) (by norm_num))

theorem Decisions.average (h : Decisions μ x k T w score E)
    (hd : Bias.Dominated μ ν (tiltCap x k))
    (hp : Bulk x k (∫ r, coarse T score r ∂ν) (-9/1000)) :
    WeightedFlags ν T (weights w) (logits x score) x k := by
  have hw (i : ι) (hi : i ∈ T) : 1 ≤ weights w i := by
    apply one_le_exp
    linarith [h.lower i hi,h.huge.nn]
  exact weightedFlags h.huge (zero_le_one.trans h.parents) h.smooth hw
    (fun i _ => h.nn i) (h.count _) h.mass h.meas h.success hp
    (scale_sum (p:=id) h.huge h.parents hd h.levels (fun i hi => mem_image_of_mem _ hi) h.failure)

end Hubbard.Cascade

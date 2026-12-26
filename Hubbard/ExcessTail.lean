module

public import Hubbard.CrowdTail
public import Hubbard.NearbyTail

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
open Counts
variable {Ω ι : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure ν] {I : Finset ι} {E : ι → Set Ω} {P : Finset ι → Prop}
    {m n d₀ : ℕ}
variable {κ : Type} {J : Finset κ} {U : κ → Finset ι} {h : ℕ}


def excess (x a : ℝ) (d₀ : ℕ) (U : κ → Finset ι) (E : ι → Set Ω) (j : κ) :=
  {r | 40*x*d₀ < a*Counts.count (U j) E r}

theorem excess_meas (x a : ℝ) (d₀ : ℕ) (he : ∀ i ∈ I, MeasurableSet (E i)) {j : κ}
    (hu : U j ⊆ I) : MeasurableSet (excess x a d₀ U E j) := by
  apply measurableSet_lt measurable_const
  refine measurable_const.mul (g:=Counts.count (U j) E) ?_
  rw [show Counts.count (U j) E = _ from funext (count_eq (U j) E)]
  exact Finset.measurable_sum _ fun i hi => measurable_const.indicator (he i (hu hi))

omit [MeasurableSpace Ω] in
theorem excess_crowd (hx : 0 < x) (ha : 0 < a) (ha' : a ≤ 20*x) (j : κ) :
    excess x a d₀ U E j ⊆ crowded U E (⌈20*x/a⌉₊*d₀) j := by
  intro r hr
  change 40*x*d₀ < a*Counts.count (U j) E r at hr
  have hd := Nat.ceil_lt_add_one (by positivity : 0 ≤ 20*x/a)
  have ht : ↑⌈20*x/a⌉₊*a ≤ 40*x := by
    have h₁ := (lt_div_iff₀ ha).mp (show ↑⌈20*x/a⌉₊ - (1:ℝ) < 20*x/a by linarith)
    linarith
  change (↑(⌈20*x/a⌉₊*d₀):ℝ) ≤ _
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hr,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) d₀)]

theorem quota_mono (hk : 0 ≤ k) (hy : 0 ≤ y) :
    quotaN x k y ≤ quotaN x k 0 := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hk



theorem excess_tail [IsProbabilityMeasure μ] (hx : 0 < x) (hk : 1 ≤ k) (hy : 0 ≤ y)
    (ha : 0 < a) (ha' : a ≤ 20*x) (hb : 2*(b+1) ≤ a)
    (ht : Tail μ I E P (quotaN x k y) a) (hp : Packable I P d₀)
    (hu : ∀ j ∈ J, U j ⊆ I) (hs : ∀ j ∈ J, ((U j).card:ℝ) ≤ exp b) :
    Tail μ J (excess x a d₀ U E) (fun A => (A : Set κ).PairwiseDisjoint U)
      (quotaN x k 0) (10*x) := by
  have hh : 1 ≤ ⌈20*x/a⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hn := (quota_mono (x:=x) (zero_le_one.trans hk) hy).trans
    (Nat.le_mul_of_pos_right _ hh)
  have hc : 10*x ≤ ↑⌈20*x/a⌉₊*(a-b-1) := by
    have ht := (div_le_iff₀ ha).mp (Nat.le_ceil (20*x/a))
    linarith only [ht,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) ⌈20*x/a⌉₊)]
  intro B hB hD hm
  refine le_trans (measureReal_mono ?_) (crowd_tail ht hp hu hs hh hn hc B hB hD hm)
  exact fun _ hr => mem_joint.mpr fun j hj => excess_crowd hx ha ha' j (mem_joint.mp hr j hj)


end Hubbard.Cascade

module

public import Hubbard.ScaleTails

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


def crowded (U : κ → Finset ι) (E : ι → Set Ω) (h : ℕ) (j : κ) : Set Ω :=
  {r | (h:ℝ) ≤ count (U j) E r}

theorem crowded_meas (h : ℕ) (he : ∀ i ∈ I, MeasurableSet (E i)) {j : κ}
    (hu : U j ⊆ I) : MeasurableSet (crowded U E h j) := by
  apply measurableSet_le measurable_const
  rw [show count (U j) E = _ from funext (count_eq (U j) E)]
  exact Finset.measurable_sum _ fun i hi => measurable_const.indicator (he i (hu hi))

omit [MeasurableSpace Ω] in
theorem crowd_count (hd : (J : Set κ).PairwiseDisjoint U) {r : Ω}
    (hr : r ∈ joint J (crowded U E h)) :
    (J.card:ℝ)*h ≤ count (J.biUnion U) E r := by
  have h' : (J : Set κ).PairwiseDisjoint (fun j => failed (U j) E r) :=
    hd.mono fun _ => filter_subset ..
  unfold failed at h'
  unfold Counts.count failed
  rw [filter_biUnion,card_biUnion h',Nat.cast_sum]
  simpa only [nsmul_eq_mul,Counts.count,failed] using
    card_nsmul_le_sum J (fun j => count (U j) E r) (h:ℝ) (mem_joint.mp hr)

theorem crowd_card (hsize : ∀ j ∈ J, ((U j).card:ℝ) ≤ A) :
    ((J.biUnion U).card:ℝ) ≤ J.card*A := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul J _ A hsize



theorem crowd_tail [IsProbabilityMeasure μ] (ht : Tail μ I E P n a) (hp : Packable I P d₀)
    (hu : ∀ j ∈ J, U j ⊆ I) (hs : ∀ j ∈ J, ((U j).card:ℝ) ≤ exp b)
    (hh : 1 ≤ h) (hn : n ≤ m*h) (hc : c ≤ h*(a-b-1)) :
    Tail μ J (crowded U E (h*d₀)) (fun A => (A : Set κ).PairwiseDisjoint U) m c := by
  intro B hB hD hm
  have hsub : B.biUnion U ⊆ I := biUnion_subset.mpr (fun j hj => hu j (hB hj))
  have h₁ : Tail μ (B.biUnion U) E P n a :=
    fun D hD => ht D (hD.trans hsub)
  have h₂ : Packable (B.biUnion U) P d₀ :=
    fun D hD => hp D (hD.trans hsub)
  have h₃ : ((B.biUnion U).card:ℝ) ≤ ↑(B.card*h)*exp b := by
    refine (crowd_card (fun j hj => hs j (hB hj))).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hh))
      (exp_pos _).le
  refine le_trans ?_ ((h₁.many h₂ (hn.trans (Nat.mul_le_mul_right h hm)) h₃).trans ?_)
  · refine measureReal_mono ?_
    intro r hr
    have h₄ := crowd_count hD hr
    simp only [Set.mem_ofPred_eq,Nat.cast_mul,mul_assoc] at h₄ ⊢
    exact h₄
  rw [exp_le_exp,neg_le_neg_iff,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)


end Hubbard.Cascade

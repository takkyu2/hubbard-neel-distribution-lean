module

public import Hubbard.TiltControls

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard
namespace Counts
variable {T : Type} [MeasurableSpace T] {μ ν : Measure T} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ι κ : Type} {I : Finset ι} {E : ι → Set T}
    {m n : ℕ} {a b c : ℝ}

def failed (I : Finset ι) (E : ι → Set T) (x : T) := I.filter (fun i => x ∈ E i)

def count (I : Finset ι) (E : ι → Set T) (x : T) : ℝ := (failed I E x).card

def joint (I : Finset ι) (E : ι → Set T) : Set T := ⋂ i ∈ I, E i

def selected (I : Finset ι) (E : ι → Set T) (m : ℕ) (P : Finset ι → Prop) :=
  ⋃ J ∈ (I.powersetCard m).filter P, joint J E

def Tail (μ : Measure T) (I : Finset ι) (E : ι → Set T) (P : Finset ι → Prop) (n : ℕ) (a : ℝ) :=
  ∀ J ⊆ I, P J → n ≤ J.card → μ.real (joint J E) ≤ Real.exp (-(J.card*a))

variable {P : Finset ι → Prop}

omit [MeasurableSpace T] in
theorem count_nonneg (I : Finset ι) (E : ι → Set T) (x : T) : 0 ≤ count I E x :=
  Nat.cast_nonneg _

omit [MeasurableSpace T] in
theorem count_le (I : Finset ι) (E : ι → Set T) (x : T) : count I E x ≤ I.card :=
  Nat.cast_le.mpr (Finset.card_filter_le ..)

omit [MeasurableSpace T] in
theorem mem_joint {x : T} {J : Finset ι} : x ∈ joint J E ↔ ∀ i ∈ J, x ∈ E i := by
  simp [joint]

omit [MeasurableSpace T] in
theorem mem_selected {x : T} :
    x ∈ selected I E m P ↔ ∃ J ⊆ failed I E x, J.card = m ∧ P J := by
  simp only [selected,Set.mem_iUnion,Finset.mem_filter,Finset.mem_powersetCard,mem_joint]
  constructor
  · rintro ⟨J,⟨⟨hI,hm⟩,hP⟩,he⟩
    exact ⟨J,fun i hi => Finset.mem_filter.mpr ⟨hI hi,he i hi⟩,hm,hP⟩
  rintro ⟨J,hJ,hm,hP⟩
  exact ⟨J,⟨⟨hJ.trans (Finset.filter_subset ..),hm⟩,hP⟩,fun i hi => (Finset.mem_filter.mp (hJ hi)).2⟩

theorem selected_meas (m : ℕ) (P : Finset ι → Prop) (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    MeasurableSet (selected I E m P) := by
  refine Finset.measurableSet_biUnion _ fun J hJ => Finset.measurableSet_biInter _ fun i hi => ?_
  exact hE i ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).1 hi)

theorem choose_exp {N : ℕ} (h : (N:ℝ) ≤ m*Real.exp b) :
    (↑(N.choose m):ℝ) ≤ Real.exp (m*(b+1)) := by
  refine (Nat.choose_le_pow_div m N).trans ?_
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h m)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_pow,mul_comm _ (_ ^ m),mul_div_assoc,← Real.exp_nat_mul,mul_add (m:ℝ),mul_one,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) m)
    (Real.exp_pos _).le

omit [IsProbabilityMeasure μ] in
theorem Tail.selected_le (h : Tail μ I E P n a) (hm : n ≤ m)
    (hb : (I.card:ℝ) ≤ m * Real.exp b) :
    μ.real (selected I E m P) ≤ Real.exp (-((m:ℝ)*(a-b-1))) := by
  let R := (I.powersetCard m).filter P
  have hu : μ.real (selected I E m P) ≤ ∑ J ∈ R, μ.real (joint J E) :=
    measureReal_biUnion_finset_le R (fun J => joint J E)
  have hv : (R.card:ℝ) ≤ Real.exp (m*(b+1)) := by
    refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le ..)) ?_
    rw [Finset.card_powersetCard]
    exact choose_exp hb
  have hh J (hJ : J ∈ R) : μ.real (joint J E) ≤ Real.exp (-((m:ℝ)*a)) := by
    obtain ⟨he,hP⟩ := Finset.mem_filter.mp hJ
    obtain ⟨hI,hc⟩ := Finset.mem_powersetCard.mp he
    simpa only [hc] using h J hI hP (hm.trans_eq hc.symm)
  refine hu.trans ((Finset.sum_le_card_nsmul R _ _ hh).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1;ring

omit [MeasurableSpace T] in
theorem count_eq (I : Finset ι) (E : ι → Set T) (x : T) :
    count I E x = ∑ i ∈ I, (E i).indicator (fun _ => (1:ℝ)) x := by
  simp only [count,failed,Set.indicator,Finset.sum_boole]

theorem integrable_count (μ : Measure T) [IsProbabilityMeasure μ]
    (hE : ∀ i ∈ I, MeasurableSet (E i)) : Integrable (count I E) μ := by
  rw [show count I E = _ from funext (count_eq I E)]
  exact integrable_finsetSum _ fun i hi => (integrable_const _).indicator (hE i hi)

theorem count_integral (μ : Measure T) [IsProbabilityMeasure μ]
    (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    (∫ x, count I E x ∂μ) = ∑ i ∈ I, μ.real (E i) := by
  simp_rw [count_eq]
  rw [integral_finsetSum _ (fun i hi => (integrable_const _).indicator (hE i hi))]
  exact Finset.sum_congr rfl fun i hi => by rw [integral_indicator (hE i hi),setIntegral_const,
    smul_eq_mul,mul_one]

end Counts
end Hubbard

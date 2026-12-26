module

public import Hubbard.Packable

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard
namespace Counts
variable {T : Type} [MeasurableSpace T] {μ ν : Measure T} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ι κ : Type} {I : Finset ι} {E : ι → Set T}
    {m n : ℕ} {a b c : ℝ}

variable {P : Finset ι → Prop} {k : ℕ}

omit [MeasurableSpace T] in
theorem Packable.over (h : Packable I P k) (m : ℕ) (E : ι → Set T) {x : T}
    (hx : (↑m:ℝ)*k ≤ count I E x) : x ∈ selected I E m P := by
  apply mem_selected.mpr
  exact h (failed I E x) (Finset.filter_subset ..) m (by
    unfold count at hx;exact_mod_cast hx)

theorem Packable.mean (h : Packable I P k) (m : ℕ) (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    (∫ x, count I E x ∂ν) ≤ (m:ℝ)*k + I.card * ν.real (selected I E m P) := by
  let S := selected I E m P
  have hs : MeasurableSet S := selected_meas m P hE
  let w := S.indicator (fun _ => (I.card:ℝ))
  have hw : Integrable w ν := (integrable_const _).indicator hs
  have hb x : count I E x ≤ (m:ℝ)*k + w x := by
    by_cases hu : x ∈ S
    · rw [show w x = I.card from Set.indicator_of_mem hu _]
      exact (count_le I E x).trans (le_add_of_nonneg_left (by positivity))
    rw [show w x = 0 from Set.indicator_of_notMem hu _,add_zero]
    exact le_of_not_ge (fun hx => hu (h.over m E hx))
  have ht := integral_mono (integrable_count ν hE) ((integrable_const _).add hw) hb
  simp only [Pi.add_apply] at ht
  rw [integral_add (integrable_const _) hw,integral_const,probReal_univ,one_smul,
    show (∫ x, w x ∂ν) = _ from integral_indicator hs,setIntegral_const,smul_eq_mul,
    mul_comm (ν.real S)] at ht
  exact ht

omit [IsProbabilityMeasure μ] in
theorem Tail.mean (h : Tail μ I E P n a) (hk : Packable I P k)
    (hm : n ≤ m) (hb : (I.card:ℝ) ≤ m * Real.exp b)
    (hE : ∀ i ∈ I, MeasurableSet (E i)) (hv : Bias.Dominated μ ν c) :
    (∫ x, count I E x ∂ν) ≤ (m:ℝ)*k + I.card * Real.exp (c - m*(a-b-1)) := by
  refine (hk.mean m hE).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (hv.drop (selected_meas m P hE)
    (h.selected_le hm hb)) (Nat.cast_nonneg _)

theorem Tail.many (h : Tail μ I E P n a) (hk : Packable I P k)
    (hm : n ≤ m) (hb : (I.card:ℝ) ≤ m * Real.exp b) :
    μ.real {x | (m:ℝ)*k ≤ count I E x} ≤ Real.exp (-((m:ℝ)*(a-b-1))) :=
  (measureReal_mono (fun _ hx => hk.over m E hx)).trans (h.selected_le hm hb)

omit [MeasurableSpace T] in
theorem any_pack (I : Finset ι) : Packable I (fun _ => True) 1 := by
  intro J _ m hm
  obtain ⟨D,hD,hc⟩ := Finset.exists_subset_card_eq (show m ≤ J.card by simpa using hm)
  exact ⟨D,hD,hc,trivial⟩

end Counts
end Hubbard

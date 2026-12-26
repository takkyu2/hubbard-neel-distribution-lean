module

public import Hubbard.TiltedLaw

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard
namespace Bias
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ] {s f g : T → ℝ} {a b c : ℝ} {U : Set T}

theorem intC (μ : Measure T) [IsProbabilityMeasure μ] (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_decompose {t u : ℝ} (hs : Continuous s)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, s x = t*f x-u*g x) :
    (∫ x, s x ∂law μ s) = t*(∫ x, f x ∂law μ s) - u*∫ x, g x ∂law μ s := by
  let := prob μ hs
  conv_lhs => arg 2;ext x;rw [h x]
  rw [integral_sub ((intC _ hf).const_mul _) ((intC _ hg).const_mul _),
    integral_const_mul,integral_const_mul]

theorem constraints {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hb : 0 ≤ b)
    (hs : Continuous s) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, s x = t*f x-u*g x) (hf' : ∀ x, f x ≤ a) (hg' : ∀ x, 0 ≤ g x)
    (hz : Real.exp b ≤ moment μ s) :
    let ν := law μ s
    b/t ≤ (∫ x, f x ∂ν) ∧ (∫ x, g x ∂ν) ≤ t*a/u ∧
      ∀ V : Set T, MeasurableSet V → ν.real V ≤ Real.exp (t*a)*μ.real V := by
  let := prob μ hs
  have hx := score_lower hs hz
  rw [mean_decompose hs hf hg h] at hx
  have hv : (∫ x, f x ∂law μ s) ≤ a :=
    (integral_mono (intC _ hf) (integrable_const _) hf').trans_eq (by simp)
  have hw : 0 ≤ ∫ x, g x ∂law μ s := integral_nonneg hg'
  refine ⟨(div_le_iff₀ ht).mpr ?_,(le_div_iff₀ hu).mpr ?_,fun _ hV =>
    domination hs ((Real.one_le_exp hb).trans hz) ?_ hV⟩
  · linarith only [hx,mul_nonneg hu.le hw]
  · linarith only [hx,hb,mul_le_mul_of_nonneg_left hv ht.le]
  intro x
  rw [h]
  exact (sub_le_self _ (mul_nonneg hu.le (hg' x))).trans
    (mul_le_mul_of_nonneg_left (hf' x) ht.le)

def Dominated (μ ν : Measure T) (a : ℝ) :=
  ∀ V : Set T, MeasurableSet V → ν.real V ≤ Real.exp a * μ.real V

theorem forbidden {t u d : ℝ} (ht : 0 < t) (hu : 0 < u) (hb : 0 ≤ b)
    (hs : Continuous s) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, s x = t*f x-u*g x) (hf' : ∀ x, f x ≤ a) (hg' : ∀ x, 0 ≤ g x)
    (hU : MeasurableSet U) (hz : ∀ x ∈ U, g x = 0) (he : ∀ x ∈ U, d ≤ f x)
    (hbound : let ν := law μ s
              Dominated μ ν (t*a) → (∫ x, g x ∂ν) ≤ t*a/u → (∫ x, f x ∂ν) < b/t) :
    μ.real U ≤ Real.exp (b-t*d) := by
  apply event_tail hs hU
  · intro x hx
    rw [h,hz x hx,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (he x hx) ht.le
  by_contra! hZ
  obtain ⟨hy,hx,hm⟩ := constraints ht hu hb hs hf hg h hf' hg' hZ.le
  exact (hbound hm hx).not_ge hy

omit [TopologicalSpace T] [CompactSpace T] [BorelSpace T] [IsProbabilityMeasure μ] in
theorem Dominated.drop {ν : Measure T} (h : Dominated μ ν a) (hU : MeasurableSet U)
    (hu : μ.real U ≤ Real.exp (-c)) : ν.real U ≤ Real.exp (a-c) := by
  rw [sub_eq_add_neg,Real.exp_add]
  exact (h _ hU).trans (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)

end Bias
end Hubbard

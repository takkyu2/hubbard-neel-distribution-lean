module

public import Hubbard.Outcomes

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard
namespace Bias
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ] {s f g : T → ℝ} {a b c : ℝ} {U : Set T}

def moment (μ : Measure T) (s : T → ℝ) := ∫ x, Real.exp (s x) ∂μ

def law (μ : Measure T) (s : T → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (Real.exp (s x) / moment μ s)

theorem int_exp (μ : Measure T) [IsProbabilityMeasure μ] (hs : Continuous s) :
    Integrable (fun x => Real.exp (s x)) μ :=
  hs.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem positive (μ : Measure T) [IsProbabilityMeasure μ] (hs : Continuous s) :
    0 < moment μ s := by
  have h : Function.support (fun x => Real.exp (s x)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (Real.exp_pos _).ne'
  rw [moment,integral_pos_iff_support_of_nonneg
    (fun x => (Real.exp_pos _).le) (int_exp μ hs),h,measure_univ]
  exact zero_lt_one

omit [CompactSpace T] [IsProbabilityMeasure μ] in
theorem expect (μ : Measure T) (hs : Continuous s) (f : T → ℝ) :
    (∫ x, f x ∂law μ s) = (∫ x, f x * Real.exp (s x) ∂μ) / moment μ s := by
  have h : Continuous (fun x => Real.exp (s x) / moment μ s) := hs.rexp.div_const _
  have h₀ : 0 ≤ moment μ s := integral_nonneg (fun _ => (Real.exp_pos _).le)
  rw [law,integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le h₀),smul_eq_mul]
    ring)

theorem prob (μ : Measure T) [IsProbabilityMeasure μ] (hs : Continuous s) :
    IsProbabilityMeasure (law μ s) := by
  have he := expect μ hs (fun _ => 1)
  rw [integral_const,smul_eq_mul,mul_one] at he
  simp only [one_mul] at he
  exact isProbabilityMeasure_iff_real.mpr (he.trans (div_self (positive μ hs).ne'))

omit [CompactSpace T] [IsProbabilityMeasure μ] in
theorem event (hs : Continuous s) (hU : MeasurableSet U) :
    (law μ s).real U = (∫ x in U, Real.exp (s x) ∂μ) / moment μ s := by
  have he := expect μ hs (U.indicator fun _ => 1)
  rw [integral_indicator hU,setIntegral_const,smul_eq_mul,mul_one] at he
  rw [he,← integral_indicator hU]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ U <;> simp [hx])

theorem domination (hs : Continuous s) (hZ : 1 ≤ moment μ s)
    (hu : ∀ x, s x ≤ a) (hU : MeasurableSet U) :
    (law μ s).real U ≤ Real.exp a * μ.real U := by
  rw [event hs hU]
  refine (div_le_self (integral_nonneg fun _ => (Real.exp_pos _).le) hZ).trans ?_
  refine (setIntegral_mono_on (int_exp μ hs).integrableOn (integrable_const _).integrableOn
    hU (fun x _ => Real.exp_le_exp.mpr (hu x))).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem event_moment (hs : Continuous s) (hU : MeasurableSet U)
    (hu : ∀ x ∈ U, a ≤ s x) : Real.exp a * μ.real U ≤ moment μ s := by
  have h := setIntegral_mono_on (integrable_const _).integrableOn (int_exp μ hs).integrableOn
    hU (fun x hx => Real.exp_le_exp.mpr (hu x hx))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h.trans (setIntegral_le_integral (int_exp μ hs) (ae_of_all _ fun _ => (Real.exp_pos _).le))

theorem event_tail (hs : Continuous s) (hU : MeasurableSet U)
    (hu : ∀ x ∈ U, a ≤ s x) (hz : moment μ s ≤ Real.exp b) :
    μ.real U ≤ Real.exp (b-a) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact (event_moment hs hU hu).trans hz

theorem tangent (a x : ℝ) :
    (a+1)*Real.exp x - x*Real.exp x ≤ Real.exp a := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at h
  linarith only [h]

theorem score_lower (hs : Continuous s) (hz : Real.exp a ≤ moment μ s) :
    a ≤ ∫ x, s x ∂law μ s := by
  have hi := ((int_exp μ hs).const_mul (a+1)).sub
    ((show Continuous (fun x => s x * Real.exp (s x)) by fun_prop).integrable_of_hasCompactSupport
      (.of_compactSpace _))
  have h := integral_mono hi (integrable_const _) (fun x => tangent a (s x))
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((int_exp μ hs).const_mul _) ((show Continuous
    (fun x => s x * Real.exp (s x)) by fun_prop).integrable_of_hasCompactSupport
      (.of_compactSpace _)),integral_const_mul,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  rw [expect μ hs s,le_div_iff₀ (positive μ hs)]
  unfold moment at *
  linarith only [hz,h]

theorem threshold (hs : Continuous s) (hU : MeasurableSet U) (hu : ∀ x ∈ U, a ≤ s x)
    (hb : Real.exp b ≤ moment μ s → (∫ x, s x ∂law μ s) < b) :
    μ.real U ≤ Real.exp (b-a) := by
  apply event_tail hs hU hu
  by_contra! hh
  exact (hb hh.le).not_ge (score_lower hs hh.le)

end Bias
end Hubbard

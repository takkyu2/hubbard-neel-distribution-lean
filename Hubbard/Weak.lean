module

public import Hubbard.Limits
public import Hubbard.Window
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

namespace Law

variable {Ω : Type} [Fintype Ω] (ρ : Law Ω)

def weight (i : Ω) : ℝ := ρ.E fun j => if i = j then 1 else 0

omit [Fintype Ω] in
theorem weight_nonneg (i : Ω) : 0 ≤ ρ.weight i := by
  rw [← ρ.const 0]
  exact ρ.mon fun _ => by simp; split <;> simp

theorem sum_weight (g : Ω → ℝ) : ∑ i, ρ.weight i * g i = ρ.E g := by
  have h (i : Ω) : ρ.weight i * g i =
      ρ.E ((g i) • (fun j => if i = j then (1:ℝ) else 0)) := by rw [map_smul]; exact mul_comm _ _
  simp_rw [h]
  rw [← map_sum]
  exact congrArg ρ.E (funext fun j => by simp [Finset.sum_apply])

theorem weights_unit : ∑ i, ρ.weight i = 1 := by
  simpa [ρ.unit] using ρ.sum_weight fun _ => 1

def measure (v : Ω → ℝ) : ProbabilityMeasure ℝ :=
  ⟨∑ i, ENNReal.ofReal (ρ.weight i) • Measure.dirac (v i), by
    constructor
    simp only [sum_apply,smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ρ.weight_nonneg i),ρ.weights_unit,
      ENNReal.ofReal_one]⟩

theorem integral_measure (v : Ω → ℝ) (g : ℝ → ℝ) :
    (∫ x, g x ∂(ρ.measure v : Measure ℝ)) = ρ.E (fun i => g (v i)) := by
  change (∫ x, g x ∂(∑ i, ENNReal.ofReal (ρ.weight i) • Measure.dirac (v i))) = _
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (ρ.weight_nonneg _),
    integral_dirac,smul_eq_mul]
  exact ρ.sum_weight _

end Law

namespace Weak

variable {r : ℝ}

/-- The endpoints have zero Lebesgue mass. -/
def uniform (r : ℝ) (hr : 0 < r) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (2*r)⁻¹ • (MeasureTheory.volume.restrict (Set.Ioc (-r) r)), by
    constructor
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc,
      show r - -r = 2*r by ring,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]⟩

def expectation (r : ℝ) (f : ℝ → ℝ) : ℝ := (∫ x in -r..r, f x) / (2*r)

theorem integral_uniform (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂(uniform r hr : Measure ℝ)) = expectation r f := by
  rw [expectation,intervalIntegral.integral_of_le (by linarith : -r ≤ r),div_eq_inv_mul]
  simp only [uniform,ProbabilityMeasure.coe_mk,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*r)⁻¹),smul_eq_mul]

theorem monomial (hr : 0 < r) (n : ℕ) :
    expectation r (fun x => x^n) = unifMoment r n := by
  rw [expectation,integral_pow,unifMoment,pow_succ,pow_succ]
  split
  · rename_i hn
    rw [hn.neg_pow]
    field_simp
    ring
  rename_i hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_pow]
  ring

end Weak
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

namespace Weak

variable {r c : ℝ} {Ω : ℕ → Type} {ρ : ∀ n, Law (Ω n)} {v : ∀ n, Ω n → ℝ}

theorem bound (hr : 0 < r) (hc : r ≤ c) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (he : ∀ x ∈ Set.Icc (-c) c, |f x - g x| < ε) :
    |expectation r f - expectation r g| ≤ ε := by
  rw [expectation,expectation,← sub_div,← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),abs_div,
    abs_of_pos (by positivity : 0 < 2*r),div_le_iff₀ (by positivity)]
  have hb (x : ℝ) (hx : x ∈ Set.uIoc (-r) r) : ‖f x - g x‖ ≤ ε := by
    rw [Set.uIoc_of_le (by linarith : -r ≤ r)] at hx
    rw [Real.norm_eq_abs]
    exact (he x ⟨(neg_le_neg hc).trans hx.1.le,hx.2.trans hc⟩).le
  simpa only [Real.norm_eq_abs,show r - -r = 2*r by ring,abs_of_pos (by positivity : 0 < 2*r)]
    using intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => f x - g x) hb

def Moments (ρ : ∀ n, Law (Ω n)) (v : ∀ n, Ω n → ℝ) (r : ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => (ρ n).E (fun i => v n i ^ k)) atTop (𝓝 (unifMoment r k))

theorem poly (hr : 0 < r) (hm : Moments ρ v r) (p : Polynomial ℝ) :
    Tendsto (fun n => (ρ n).E (fun i => p.eval (v n i))) atTop
      (𝓝 (expectation r (fun x => p.eval x))) := by
  induction p using Polynomial.induction_on' with
  | add p q ih ik =>
    simp only [Polynomial.eval_add,Law.add,expectation,
      intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _),add_div]
    exact ih.add ik
  | monomial k a =>
    simp only [Polynomial.eval_monomial,Law.mul,expectation,intervalIntegral.integral_const_mul,
      mul_div_assoc]
    simpa only [← monomial hr, expectation] using (hm k).const_mul a

theorem continuous_test (hr : 0 < r) (hc : r ≤ c) (hv : ∀ n i, |v n i| ≤ c)
    (hm : Moments ρ v r) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => (ρ n).E fun i => f (v n i)) atTop (𝓝 (expectation r f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ε/3 := by positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-c) c f hf.continuousOn _ h
  have hl := bound hr hc p.continuous hf hp
  filter_upwards [Metric.tendsto_nhds.mp (poly hr hm p) _ h] with n hn
  have hi : |(ρ n).E (fun i => p.eval (v n i)) - (ρ n).E (fun i => f (v n i))| ≤ ε/3 := by
    rw [← Law.sub]
    exact (ρ n).abs_bound fun i => (hp _ (abs_le.mp (hv n i))).le
  rw [Real.dist_eq,abs_lt] at hn ⊢
  rw [abs_le] at hl hi
  constructor <;> linarith

theorem distribution [∀ n, Fintype (Ω n)] (hr : 0 < r) (hc : r ≤ c)
    (hv : ∀ n i, |v n i| ≤ c) (hm : Moments ρ v r) :
    Tendsto (fun n => (ρ n).measure (v n)) atTop (𝓝 (uniform r hr)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [Law.integral_measure,integral_uniform]
  exact continuous_test hr hc hv hm f.continuous

end Weak
end Hubbard

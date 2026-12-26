module

public import Hubbard.FrozenMean

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

variable {a b C x y z : ℝ} {u w d : Space X → ℝ} (v : Ket X)

theorem cost_square (ha : 0 < a) (hz : |x-y| ≤ z) :
    |x^2-y^2| ≤ a*x^2 + (a⁻¹+1)*z^2 := by
  have hl : 2 * |x| * |x-y| ≤ a*x^2 + a⁻¹ * (x-y)^2 := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add,← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne']
    nlinarith only [sq_nonneg (a*|x|-|x-y|),
      show (a*|x|)^2 = a^2*x^2 by rw [mul_pow,sq_abs],sq_abs (x-y)]
  calc
    _ = |2*x*(x-y)-(x-y)^2| := by congr 1;ring
    _ ≤ |2*x*(x-y)| + |(x-y)^2| := abs_sub _ _
    _ ≤ a*x^2 + (a⁻¹+1)*(x-y)^2 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (x-y))]
      linarith only [hl]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((sq_abs (x-y)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hz 2)) (by positivity))

theorem cost_scaled (ha : 0 < a) (hz : |x-y| ≤ z) (hb : |b| ≤ C) :
    |b*x^2-b*y^2| ≤ C*a*x^2 + C*(a⁻¹+1)*z^2 := by
  rw [← mul_sub,abs_mul,mul_assoc C,mul_assoc C,← mul_add]
  exact mul_le_mul hb (cost_square ha hz) (abs_nonneg _) ((abs_nonneg _).trans hb)

theorem amplitude_dist (D : IMS.Frame o) (v w : Ket X) (q : Config X) :
    |D.amplitude v q - D.amplitude w q| ≤ D.amplitude (v-w) q := by
  unfold IMS.Frame.amplitude
  rw [Matrix.mulVec_sub]
  exact abs_norm_sub_norm_le _ _

theorem empirical_diff (ha : 0 < a) (hd : ∀ r, |d r| ≤ C) (w : Ket X) (r : Space X) :
    |empirical G o v d r - empirical G o w d r| ≤
      C*a*mass v + C*(a⁻¹+1)*mass (v-w) := by
  let D := binaryFrame G o r
  rw [empirical,empirical,← Finset.sum_sub_distrib,← D.amplitude_sum v,
    ← D.amplitude_sum (v-w),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun q _ => cost_scaled ha (amplitude_dist o D v w q) (hd _))

theorem quant_diff (h : MeasurePreserving opposite (ref p) (ref p))
    (ha : 0 < a) (cd : Continuous d) (hd : ∀ r, |d r| ≤ C) (w : Ket X) :
    |(ev v (quantize G o p (fun x => d x))).re - (ev w (quantize G o p (fun x => d x))).re| ≤
      C*a*mass v + C*(a⁻¹+1)*mass (v-w) := by
  have hi z := (empirical_cont G o z cd).integrable_of_hasCompactSupport
    (μ:=base X p) (.of_compactSpace _)
  rw [← ex_real G o v p cd,← ex_real G o w p cd,← empirical_integral G o v h cd,
    ← empirical_integral G o w h cd,← integral_sub (hi v) (hi w)]
  apply (abs_integral_le_integral_abs).trans
  exact (integral_mono ((hi v).sub (hi w)).abs (integrable_const _)
    (fun r => empirical_diff G o v ha hd w r)).trans_eq (by simp)

theorem ray_sub (u w : Space X → ℝ) (r : Space X) :
    ray G o v u r - ray G o v w r = ray G o v (fun x => u x - w x) r := by
  unfold ray IMS.Frame.wave IMS.Frame.diag
  simp only [Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib,Matrix.sub_mulVec]

section
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  {μ : Measure T} [IsFiniteMeasure μ] {F H U D : T → ℝ} {K J : ℝ}

theorem integrated_error (cF : Continuous F) (cH : Continuous H)
    (cU : Continuous U) (cD : Continuous D)
    (h : ∀ r, |F r - H r| ≤ K * U r + J * D r) :
    |(∫ r, F r ∂μ) - ∫ r, H r ∂μ| ≤ K * (∫ r, U r ∂μ) + J * ∫ r, D r ∂μ := by
  have hi {f : T → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub (hi cF) (hi cH),← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi cU).const_mul _) ((hi cD).const_mul _)]
  exact abs_integral_le_integral_abs.trans
    (integral_mono ((hi cF).sub (hi cH)).abs (((hi cU).const_mul _).add
      ((hi cD).const_mul _)) h)

end

def test (p : ProbabilityMeasure Axis) (u d : Space X → ℝ) (r : Space X) :=
  (ev (ray G o v u r) (quantize G o p (fun x => d x))).re

@[fun_prop] theorem test_cont (p : ProbabilityMeasure Axis) (cu : Continuous u) (d : Space X → ℝ) :
    Continuous (test G o v p u d) :=
  Complex.continuous_re.comp ((continuous_ev _).comp (ray_cont G o v cu))

end Readout
end Hubbard.Electron

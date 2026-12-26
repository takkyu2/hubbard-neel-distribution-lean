module

public import XXZ.Model
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

/-- Characters are indexed by two phases, so both representatives ±π give the same point. -/
abbrev Brillouin := Circle × Circle
def Q : Brillouin := (-1, -1)

def wave (x : Cell) (k : Brillouin) : ℂ :=
  ((k.1 ^ x.1 * k.2 ^ x.2 : Circle) : ℂ)

def Spectrum (f : Cell → ℝ) (μ : Measure Brillouin) : Prop :=
  IsFiniteMeasure μ ∧ ∀ x, (∫ k, wave x k ∂μ) = (f x : ℂ)

namespace Fourier

@[simp] theorem wave_zero (k : Brillouin) : wave 0 k = 1 := by simp [wave]

theorem wave_add (x y : Cell) (k : Brillouin) :
    wave (x + y) k = wave x k * wave y k := by
  unfold wave
  simp only [Prod.fst_add, Prod.snd_add, zpow_add, Circle.coe_mul]
  ring

theorem wave_mul (x : Cell) (k l : Brillouin) :
    wave x (k*l) = wave x k * wave x l := by
  unfold wave
  simp only [Prod.fst_mul, Prod.snd_mul, mul_zpow, Circle.coe_mul]
  ring

@[simp] theorem wave_norm (x : Cell) (k : Brillouin) : ‖wave x k‖ = 1 :=
  Circle.norm_coe _

theorem wave_continuous (x : Cell) : Continuous (wave x) := by
  unfold wave
  fun_prop

theorem wave_neg (x : Cell) (k : Brillouin) :
    wave (-x) k = conj (wave x k) := by
  simp [wave, ← Circle.coe_inv_eq_conj]

theorem wave_Q (x : Cell) : wave x Q = (((-1 : ℝ) ^ (x.1+x.2)) : ℂ) := by
  simp [Q, wave, zpow_add₀ (show (-1:ℂ) ≠ 0 by norm_num)]

theorem wave_step (a : Bool) (k : Brillouin) :
    wave (step a) k = if a then (k.2:ℂ) else (k.1:ℂ) := by
  cases a <;> simp [wave, step]

open Set TopologicalSpace

/-- The integration variable is a pair of phases, with normalized Haar reference measure. -/
def full : PositiveCompacts Brillouin := ⟨⟨univ,isCompact_univ⟩, by simp⟩

abbrev dk := Measure.haarMeasure full
instance : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self (K₀ := full)⟩

theorem phase_ne_one {n : ℤ} (hn : n ≠ 0) : ∃ z : Circle, (z ^ n : Circle) ≠ 1 := by
  refine ⟨Circle.exp (Real.pi / n), ?_⟩
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hn : (n:ℝ) ≠ 0)]
  exact Circle.exp_pi_ne_one

theorem separation {x : Cell} (hx : x ≠ 0) : ∃ k, wave x k ≠ 1 := by
  by_cases h : x.1 = 0
  · obtain ⟨z,hz⟩ := phase_ne_one (show x.2 ≠ 0 from fun h' => hx (Prod.ext h h'))
    refine ⟨(1,z),?_⟩
    simpa [wave] using (show ((z ^ x.2 : Circle) : ℂ) ≠ 1 from fun he => hz (Subtype.ext he))
  obtain ⟨z,hz⟩ := phase_ne_one h
  refine ⟨(z,1),?_⟩
  simpa [wave] using (show ((z ^ x.1 : Circle) : ℂ) ≠ 1 from fun he => hz (Subtype.ext he))

theorem orthogonality (x : Cell) : (∫ k, wave x k ∂dk) = if x = 0 then 1 else 0 := by
  split
  · rename_i hx
    simp [hx]
  rename_i hx
  obtain ⟨l,hl⟩ := separation hx
  have e := integral_mul_left_eq_self (μ := dk) (wave x) l
  simp_rw [wave_mul] at e
  rw [integral_const_mul] at e
  exact (mul_eq_zero.mp ((sub_mul (wave x l) 1 _).trans (by rw [one_mul, e, sub_self]))).resolve_left
    (sub_ne_zero.mpr hl)

/-- Positive type in real test vectors. Symmetry will also be used to cancel the sine part. -/
def Positive (f : Cell → ℝ) : Prop :=
  ∀ (F : Finset Cell) (v : F → ℝ), 0 ≤ ∑ i, ∑ j, v i * v j * f (j.val - i.val)

def raw (f : Cell → ℝ) (F : Finset Cell) (k : Brillouin) : ℂ :=
  ∑ i : F, ∑ j : F, wave (i.val - j.val) k * (f (j.val - i.val) : ℂ)

theorem raw_cont (f : Cell → ℝ) (F : Finset Cell) : Continuous (raw f F) := by
  unfold raw
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (wave_continuous _).mul continuous_const

theorem real_raw {f : Cell → ℝ} (hs : ∀ x, f (-x) = f x) (F : Finset Cell) (k : Brillouin) :
    ((raw f F k).re : ℂ) = raw f F k := by
  have h : conj (raw f F k) = raw f F k := by
    simp only [raw, map_sum, map_mul, Complex.conj_ofReal, ← wave_neg, neg_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hs (i.val - j.val), neg_sub]
  exact (Complex.conj_eq_iff_re.mp h)

theorem raw_nonneg {f : Cell → ℝ} (hp : Positive f) (F : Finset Cell) (k : Brillouin) :
    0 ≤ (raw f F k).re := by
  have h := add_nonneg (hp F fun i => (wave i.val k).re) (hp F fun i => (wave i.val k).im)
  apply h.trans_eq
  simp only [raw, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg i.val, wave_add, wave_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

def overlaps (F : Finset Cell) (x : Cell) : ℝ :=
  (∑ i : F, if i.val + x ∈ F then (1 : ℝ) else 0) / (F.card : ℝ)

theorem raw_coeff (f : Cell → ℝ) (F : Finset Cell) (x : Cell) :
    (∫ k, wave x k * raw f F k ∂dk) =
      (∑ i : F, if i.val + x ∈ F then (1 : ℂ) else 0) * (f x : ℂ) := by
  have h (i j : F) : Integrable (fun k => wave x k *
      (wave (i.val - j.val) k * (f (j.val - i.val) : ℂ))) dk :=
    ((wave_continuous _).mul ((wave_continuous _).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [raw, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp_rw [← mul_assoc, ← wave_add, integral_mul_const, orthogonality]
  have he (j : F) : x + (i.val - j.val) = 0 ↔ j.val = i.val + x := by
    rw [← add_sub_assoc, sub_eq_zero, add_comm, eq_comm]
  simp_rw [he]
  split
  · rename_i hi
    rw [Finset.sum_eq_single (⟨i.val+x,hi⟩ : F)]
    · simp
    · intro j _ hj
      simp [show j.val ≠ i.val + x from fun h' => hj (Subtype.ext h')]
    · simp
  rename_i hi
  rw [zero_mul]
  exact Finset.sum_eq_zero (fun j _ => by
    simp [show j.val ≠ i.val + x from fun h' => hi (h' ▸ j.property)])

def weight (f : Cell → ℝ) (F : Finset Cell) (k : Brillouin) : ℝ :=
  4 / (F.card : ℝ) * (raw f F k).re

theorem weight_cont (f : Cell → ℝ) (F : Finset Cell) : Continuous (weight f F) :=
  continuous_const.mul (Complex.continuous_re.comp (raw_cont f F))

theorem weight_nonneg {f : Cell → ℝ} (hp : Positive f) (F : Finset Cell) (k : Brillouin) :
    0 ≤ weight f F k :=
  mul_nonneg (by positivity) (raw_nonneg hp F k)

def approx (f : Cell → ℝ) (F : Finset Cell) : Measure Brillouin :=
  dk.withDensity fun k => ENNReal.ofReal (weight f F k)

theorem approx_coeff {f : Cell → ℝ} (hp : Positive f) (hs : ∀ x, f (-x) = f x)
    (F : Finset Cell) (x : Cell) :
    (∫ k, wave x k ∂approx f F) = 4 * (overlaps F x : ℂ) * (f x : ℂ) := by
  rw [approx, integral_withDensity_eq_integral_toReal_smul (weight_cont f F).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h (k) : (ENNReal.ofReal (weight f F k)).toReal • wave x k =
      (4 / (F.card : ℂ)) * (wave x k * raw f F k) := by
    rw [ENNReal.toReal_ofReal (weight_nonneg hp F k), Complex.real_smul, weight,
      Complex.ofReal_mul, real_raw hs]
    push_cast
    ring
  simp_rw [h]
  rw [integral_const_mul, raw_coeff, overlaps]
  push_cast
  simp only [apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero]
  ring

theorem approx_prob {f : Cell → ℝ} (hp : Positive f) (hs : ∀ x, f (-x) = f x)
    (hu : f 0 = 1/4) {F : Finset Cell} (hn : F.Nonempty) :
    IsProbabilityMeasure (approx f F) := by
  have hn' : (F.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hn
  have ho : overlaps F 0 = 1 := by simp [overlaps, hn']
  have he := approx_coeff hp hs F 0
  simp [hu, ho] at he
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact he

def box (n : ℕ) : Finset Cell :=
  Finset.Icc (0:ℤ) n ×ˢ Finset.Icc (0:ℤ) n

theorem box_size (n : ℕ) : (box n).card = (n+1)^2 := by
  simp [box, Int.card_Icc, sq]

theorem box_nonempty (n : ℕ) : (box n).Nonempty := ⟨0, by simp [box]⟩

theorem overlap_eq (F : Finset Cell) (x : Cell) :
    overlaps F x = ((F.filter fun i => i + x ∈ F).card : ℝ) / (F.card : ℝ) := by
  unfold overlaps
  rw [Finset.sum_coe_sort F (fun i => if i + x ∈ F then (1:ℝ) else 0), Finset.sum_boole]

theorem overlap_limit (x : Cell) :
    Tendsto (fun n => overlaps (box n) x) atTop (𝓝 1) := by
  let d : ℕ := x.1.natAbs + x.2.natAbs
  apply (tendsto_add_atTop_iff_nat (2*d)).mp
  have ht : Tendsto (fun n : ℕ => (((n+1:ℕ) : ℝ) / (((n+1:ℕ) : ℝ) + (2*d:ℕ)))^2)
      atTop (𝓝 1) := by
    simpa using (((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_natCast_div_add_atTop (↑(2*d) : ℝ))).pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
  · intro n
    let J := Finset.Icc (d:ℤ) (n+d)
    have hc : J.card = n+1 := by rw [Int.card_Icc]; omega
    have hi : J ×ˢ J ⊆ (box (n+2*d)).filter fun i => i + x ∈ box (n+2*d) := by
      intro i h
      simp only [J, box, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter,
        Prod.fst_add, Prod.snd_add] at *
      unfold d at *
      omega
    have he := Finset.card_le_card hi
    rw [Finset.card_product, hc] at he
    dsimp only
    rw [overlap_eq, box_size, div_pow, show n+2*d+1 = n+1+2*d by omega, Nat.cast_pow,
      Nat.cast_add (n+1)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [sq]
    exact_mod_cast he
  intro n
  dsimp only
  rw [overlap_eq, div_le_iff₀ (by rw [box_size]; positivity), one_mul]
  exact_mod_cast Finset.card_filter_le _ _

/-- Real positive-type sequences of one-spin normalization have a finite representing measure.
The finite positive densities converge on every character along the same subsequence. -/
theorem exists_spectrum {f : Cell → ℝ} (hp : Positive f) (hs : ∀ x, f (-x) = f x)
    (hu : f 0 = 1 / 4) : ∃ μ, Spectrum f μ := by
  let ρ : ℕ → ProbabilityMeasure Brillouin := fun n =>
    ⟨approx f (box n), approx_prob hp hs hu (box_nonempty n)⟩
  obtain ⟨ν,_,u,hu',ht⟩ := isCompact_univ.tendsto_subseq (x := ρ) fun _ => mem_univ _
  refine ⟨ENNReal.ofReal (1/4) • (ν : Measure Brillouin), ⟨by simp⟩, ?_⟩
  intro x
  have he := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
    (BoundedContinuousFunction.mkOfCompact ⟨wave x, wave_continuous x⟩)
  change Tendsto (fun n => ∫ k, wave x k ∂approx f (box (u n))) atTop
    (𝓝 (∫ k, wave x k ∂(ν : Measure Brillouin))) at he
  simp_rw [approx_coeff hp hs] at he
  have hu'' := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((overlap_limit x).comp hu'.tendsto_atTop))
  have heq := tendsto_nhds_unique he ((hu''.const_mul 4).mul_const (f x : ℂ))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4),
    Complex.real_smul, heq]
  push_cast
  ring

def line (n : ℕ) (z : Circle) : ℂ :=
  (∑ i ∈ Finset.range (n+1), (z:ℂ)^i) / ((n+1:ℕ) : ℂ)

theorem line_interval (n : ℕ) (z : Circle) :
    (∑ i ∈ Finset.Icc (0:ℤ) n, ((z ^ i : Circle) : ℂ)) =
    ∑ i ∈ Finset.range (n+1), (z:ℂ) ^ i := by
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => (i:ℤ))
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    exact ⟨i.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    simp

theorem line_limit (z : Circle) :
    Tendsto (fun n => line n z) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  split
  · rename_i hz
    subst z
    have h (n : ℕ) : line n 1 = 1 := by
      have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [line, hn]
    simp_rw [h]
    exact tendsto_const_nhds
  rename_i hz
  have hz' : (z:ℂ) ≠ 1 := fun h => hz (Subtype.ext h)
  apply squeeze_zero_norm (a := fun n => (2 / ‖(z:ℂ)-1‖) / ((n+1:ℕ):ℝ))
  · intro n
    rw [line, geom_sum_eq hz', norm_div, norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
      (by positivity)
    exact (norm_sub_le _ _).trans_eq (by simp; norm_num)
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

def amplitude (F : Finset Cell) (k : Brillouin) : ℂ :=
  (∑ i : F, wave i.val k) / (F.card : ℂ)

theorem amplitude_bound (F : Finset Cell) (k : Brillouin) : ‖amplitude F k‖ ≤ 1 := by
  rw [amplitude, norm_div, Complex.norm_natCast]
  by_cases h : F.card = 0
  · simp [h]
  have h' : (0:ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_iff₀ h', one_mul]
  exact (norm_sum_le _ _).trans_eq (by simp)

theorem amplitude_box (n : ℕ) (k : Brillouin) :
    amplitude (box n) k = line n k.1 * line n k.2 := by
  rw [amplitude, box_size, Nat.cast_pow, Finset.sum_coe_sort (box n) (fun i => wave i k),
    box, Finset.sum_product, line, line, ← line_interval, ← line_interval,
    div_mul_div_comm, Finset.sum_mul_sum, sq]
  simp only [wave, Circle.coe_mul]

theorem amplitude_limit (k : Brillouin) :
    Tendsto (fun n => amplitude (box n) k) atTop (𝓝 (if k = 1 then 1 else 0)) := by
  simp_rw [amplitude_box]
  have e : (if k.1 = 1 then (1:ℂ) else 0) * (if k.2 = 1 then (1:ℂ) else 0) =
      (if k = 1 then 1 else 0) := by
    simp only [Prod.ext_iff, Prod.fst_one, Prod.snd_one]
    split_ifs <;> simp_all
  rw [← e]
  exact (line_limit k.1).mul (line_limit k.2)

def test (F : Finset Cell) (k : Brillouin) : ℂ :=
  conj (amplitude F (Q*k)) * amplitude F (Q*k)

theorem test_limit (k : Brillouin) : Tendsto (fun n => test (box n) k) atTop
    (𝓝 (({Q} : Set Brillouin).indicator (fun _ => (1:ℂ)) k)) := by
  have h := amplitude_limit (Q*k)
  have he : Q*k = 1 ↔ k = Q := by
    have hq : Q*Q = 1 := by ext <;> simp [Q]
    conv_lhs => rhs; rw [← hq]
    exact mul_left_cancel_iff
  simp only [he] at h
  have ht := (Complex.continuous_conj.continuousAt.tendsto.comp h).mul h
  by_cases hk : k = Q <;> simpa [test,hk, Set.indicator, Function.comp_def] using ht

theorem test_sum (F : Finset Cell) (k : Brillouin) :
    test F k = (∑ i : F, ∑ j : F, wave (j.val-i.val) (Q*k)) / (F.card : ℂ)^2 := by
  simp only [test, amplitude, map_div₀, map_natCast, map_sum, div_mul_div_comm,
    Finset.sum_mul_sum, ← wave_neg, ← wave_add, neg_add_eq_sub, sq]

theorem test_bound (F : Finset Cell) (k : Brillouin) : ‖test F k‖ ≤ 1 := by
  simp only [test,norm_mul,RCLike.norm_conj]
  exact (mul_le_mul (amplitude_bound F _) (amplitude_bound F _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem test_cont (F : Finset Cell) : Continuous (test F) := by
  have h : Continuous (amplitude F) := by
    exact (continuous_finsetSum _ (fun i _ => wave_continuous i.val)).div_const _
  have h' := h.comp (continuous_const.mul continuous_id : Continuous fun k : Brillouin => Q*k)
  exact (Complex.continuous_conj.comp h').mul h'

theorem integral_test {μ : Measure Brillouin} [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ k, test (box n) k ∂μ) atTop (𝓝 (μ.real {Q} : ℂ)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n => test (box n))
    (f := ({Q} : Set Brillouin).indicator fun _ => (1:ℂ)) (fun _ => (1:ℝ))
    (fun _ => (test_cont _).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall (test_bound _)) (Eventually.of_forall test_limit)
  simpa only [integral_indicator_const _ (measurableSet_singleton _),Complex.real_smul,mul_one] using h

def meanSquare (f : Cell → ℝ) (F : Finset Cell) : ℝ :=
  (∑ i : F, ∑ j : F, (-1:ℝ) ^ ((j.val-i.val).1+(j.val-i.val).2) *
    f (j.val-i.val)) / (F.card:ℝ)^2

theorem read_test {μ : Measure Brillouin} {f : Cell → ℝ} (h : Spectrum f μ) (F : Finset Cell) :
    (∫ k, test F k ∂μ) = (meanSquare f F : ℂ) := by
  have := h.1
  have hi (x : Cell) : Integrable (fun k => wave x (Q*k)) μ :=
    ((wave_continuous _).comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [test_sum]
  rw [integral_div, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => hi (j.val-i.val)), meanSquare]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi (j.val-i.val))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [wave_mul,integral_const_mul,h.2,wave_Q]
  push_cast
  rfl

/-- The staggered square-window second moment reads exactly the Q atom in the limit. -/
theorem atom {μ : Measure Brillouin} {f : Cell → ℝ} (h : Spectrum f μ) :
    Tendsto (fun n => meanSquare f (box n)) atTop (𝓝 (μ.real {Q})) := by
  have := h.1
  have t := integral_test (μ := μ)
  simp_rw [read_test h] at t
  simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.continuousAt.tendsto.comp t

theorem total_mass {μ : Measure Brillouin} {f : Cell → ℝ} (h : Spectrum f μ) :
    μ.real univ = f 0 := by
  simpa using h.2 0

end Fourier
end Hubbard

module

public import Hubbard.ReplaceMode

@[expose] public section
noncomputable section
open Classical Filter Topology Set
namespace Hubbard.ChargeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {c : ℝ}

structure Probe (n : ℕ) where
  size : ℕ
  point : Fin size → ℝ
  coef : Fin size → ℝ
  inside : ∀ i, point i ∈ Icc 0 1
  mass : ∑ i, |coef i| ≤ 1
  cancel : ∀ j : ℕ, j < n → ∑ i, coef i * (point i)^j = 0

namespace Probe

def read (p : Probe n) (f : ℝ → E) := ∑ i, p.coef i • f (p.point i)

theorem read_bound (p : Probe n) (hc : 0 ≤ c) {f : ℝ → E}
    (h : ∀ t ∈ Icc 0 1, ‖f t‖ ≤ c) : ‖p.read f‖ ≤ c := by
  refine (norm_sum_le ..).trans ?_
  refine (Finset.sum_le_sum (fun i _ => ?_ : ∀ i ∈ Finset.univ,
    ‖p.coef i • f (p.point i)‖ ≤ |p.coef i| * c)).trans ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ (p.inside i)) (abs_nonneg _)
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hc p.mass

def shrink (p : Probe (n+1)) (t : ℝ) (ht : t ∈ Icc 0 1) : Probe n where
  size := p.size
  point i := t * p.point i
  coef i := p.coef i * p.point i
  inside i := ⟨mul_nonneg ht.1 (p.inside i).1,(mul_le_of_le_one_left (p.inside i).1 ht.2).trans (p.inside i).2⟩
  mass := by
    refine (Finset.sum_le_sum ?_).trans p.mass
    intro i _
    rw [abs_mul,abs_of_nonneg (p.inside i).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (p.inside i).2
  cancel j hj := by
    have he (i : Fin p.size) : p.coef i * p.point i * (t * p.point i)^j =
        t^j * (p.coef i * p.point i^(j+1)) := by rw [mul_pow,pow_succ];ring
    simp only [he,← Finset.mul_sum,p.cancel (j+1) (by omega),mul_zero]

theorem reset (p : Probe (n+1)) (f : ℝ → E) :
    ∑ i, p.coef i • f (0*p.point i) = 0 := by
  have h := p.cancel 0 (by omega)
  simp only [pow_zero,mul_one] at h
  simp only [zero_mul,← Finset.sum_smul,h,zero_smul]

variable {f g : ℝ → E}

theorem dilate (p : Probe (n+1)) (hd : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun v => ∑ i, p.coef i • f (v*p.point i)) ((p.shrink t ht).read g) t := by
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  have hh := (hd _ ((p.shrink t ht).inside i)).scomp t ((hasDerivAt_id' t).mul_const (p.point i))
  simpa only [Function.comp_def,one_mul,smul_smul] using! hh.const_smul (p.coef i)

theorem lift (p : Probe (n+1)) (hd : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (h : ∀ q : Probe n, ‖q.read g‖ ≤ c) : ‖p.read f‖ ≤ c := by
  let D (t : ℝ) := ∑ i, p.coef i • f (t*p.point i)
  have hh : DifferentiableOn ℝ D (Icc 0 1) :=
    fun t ht => (p.dilate hd t ht).differentiableAt.differentiableWithinAt
  have hb (t : ℝ) (ht : t ∈ Ico 0 1) : ‖derivWithin D (Icc 0 1) t‖ ≤ c := by
    have hm := Ico_subset_Icc_self ht
    rw [(p.dilate hd t hm).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t hm)]
    exact h _
  have he := norm_image_sub_le_of_norm_deriv_le_segment hh hb 1 (right_mem_Icc.mpr zero_le_one)
  unfold D at he
  rwa [reset,sub_zero,sub_zero,mul_one,show (∑ i, p.coef i • f (1*p.point i)) = p.read f by
    simp only [one_mul,read]] at he

theorem plus (p : Probe n) (f g : ℝ → E) :
    p.read (fun t => f t + g t) = p.read f + p.read g := by
  simp [read,smul_add,Finset.sum_add_distrib]

theorem scale (p : Probe n) (c : ℝ) (f : ℝ → E) :
    p.read (fun t => c • f t) = c • p.read f := by
  simp only [read,Finset.smul_sum,smul_comm c]

theorem sum {I : Type*} (p : Probe n) (s : Finset I) (f : I → ℝ → E) :
    p.read (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, p.read (f i) := by
  simp only [read,Finset.smul_sum]
  exact Finset.sum_comm

theorem clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Probe n) (L : E →L[ℝ] F) (f : ℝ → E) :
    L (p.read f) = p.read (fun t => L (f t)) := by simp [read]

end Probe
end Hubbard.ChargeFlow

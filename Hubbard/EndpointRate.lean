module

public import Hubbard.QuadraticGrid

@[expose] public section
noncomputable section
open Classical Filter Topology Set
namespace Hubbard.ChargeFlow
namespace Grid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n j : ℕ} {c t : ℝ} {f g : ℝ → E}


/-- Forward samples, with the central summand set to zero by the convention
that division by zero is zero. Only nonnegative times are used. -/
def estimate (n : ℕ) (f : ℝ → E) :=
  ∑ i : Index n, (weight i / node i) • (f 0 - f (node i))

def fee (n : ℕ) := 2 * count n * (n:ℝ)^2

theorem ratio (i : Index n) : |weight i / node i| ≤ (n:ℝ)^2 := by
  by_cases h : i = center n
  · rw [h,zero_node,div_zero,abs_zero]
    positivity
  have hh := node_separated i h
  have hp : 0 < node i := lt_of_not_ge fun hle =>
    (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg (n:ℝ))))
      (zero_lt_one.trans_le hh)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  exact (weight_bound i).trans hh

theorem cost (n : ℕ) : ∑ i : Index n, |weight i / node i| ≤ count n * (n:ℝ)^2 :=
  sum_le _ _ ratio

theorem estimate_bound (n : ℕ) (h : ∀ t ∈ Icc 0 1, ‖f t‖ ≤ c) :
    ‖estimate n f‖ ≤ fee n * c := by
  have h0 := h _ (left_mem_Icc.mpr zero_le_one)
  have hc := (norm_nonneg _).trans h0
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (g:=fun i : Index n => |weight i / node i| * (c+c)) (fun i _ => ?_)).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (add_le_add h0 (h _ (node_inside i)))) (abs_nonneg _)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (cost n) (add_nonneg hc hc)).trans_eq (by unfold fee;ring)



def secant (f g : ℝ → E) (i : Index n) (t : ℝ) :=
  if i = center n then t • g 0 else (weight i / node i) • (f (t*node i) - f 0)

theorem secant_d (hd : ∀ z ∈ Icc 0 1, HasDerivAt f (g z) z)
    (i : Index n) (ht : t ∈ Icc 0 1) :
    HasDerivAt (secant f g i) (weight i • g (t * node i)) t := by
  unfold secant
  by_cases hi : i = center n
  · subst i
    simp only [ite_true,unit_weight,zero_node,mul_zero,one_smul]
    simpa using (hasDerivAt_id' t).smul_const (g 0)
  have hh : node i ≠ 0 := by
    intro h
    have hp := node_separated i hi
    rw [h,zero_mul] at hp
    exact one_pos.not_ge hp
  have ht' : t*node i ∈ Icc 0 1 := (sample n t ht).inside i
  have h := (hd _ ht').scomp t ((hasDerivAt_id' t).mul_const (node i))
  simpa only [ite_eq_right hi,Function.comp_def,one_mul,smul_smul,
    div_mul_cancel₀ _ hh] using! (h.sub_const (f 0)).const_smul (weight i / node i)



theorem secant_zero (n : ℕ) (f g : ℝ → E) : ∑ i : Index n, secant f g i 0 = 0 := by
  simp [secant]

theorem secant_one (n : ℕ) (f g : ℝ → E) :
    ∑ i : Index n, secant f g i 1 = g 0 - estimate n f := by
  have he (i : Index n) : secant f g i 1 = (if i = center n then g 0 else 0) -
      (weight i/node i) • (f 0 - f (node i)) := by
    by_cases hi : i = center n
    · simp [hi,secant,zero_node]
    simp [secant,hi,← smul_neg]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,estimate]

theorem secant_sum (hd : ∀ z ∈ Icc 0 1, HasDerivAt f (g z) z)
    (n : ℕ) (ht : t ∈ Icc 0 1) :
    HasDerivAt (fun u => ∑ i : Index n, secant f g i u)
      (count n • (sample n t ht).read g) t := by
  have he : count n • (sample n t ht).read g =
      ∑ i : Index n, weight i • g (t*node i) := by
    simp only [sample,Probe.read,Finset.smul_sum,smul_smul,
      mul_div_cancel₀ _ (count_pos n).ne']
    rfl
  rw [he]
  exact HasDerivAt.fun_sum (fun i _ => secant_d hd i ht)

theorem recover (hd : ∀ z ∈ Icc 0 1, HasDerivAt f (g z) z)
    (h : ∀ q : Probe n, ‖q.read g‖ ≤ c) :
    ‖g 0 - estimate n f‖ ≤ count n * c := by
  let D (u : ℝ) := ∑ i : Index n, secant f g i u
  have hh : DifferentiableOn ℝ D (Icc 0 1) :=
    fun t ht => (secant_sum hd n ht).differentiableAt.differentiableWithinAt
  have hb (t : ℝ) (ht : t ∈ Ico 0 1) :
      ‖derivWithin D (Icc 0 1) t‖ ≤ count n * c := by
    have hm := Ico_subset_Icc_self ht
    rw [(secant_sum hd n hm).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t hm),norm_smul,Real.norm_of_nonneg (count_pos n).le]
    exact mul_le_mul_of_nonneg_left (h _) (count_pos n).le
  have he := norm_image_sub_le_of_norm_deriv_le_segment hh hb 1 (right_mem_Icc.mpr zero_le_one)
  unfold D at he
  rwa [secant_zero,secant_one,sub_zero,sub_zero,mul_one] at he


end Grid
end Hubbard.ChargeFlow

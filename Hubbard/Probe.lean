module

public import Hubbard.Window

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
namespace Probe
open Finset Real
variable {J I : Type} [Fintype J] [Fintype I]

def sign (b : Bool) : ℝ := if b then 1 else -1
def prob (x : ℝ) (b : Bool) : ℝ := (1 + sign b * x)/2

def amp (u : J → ℝ) (η : J → Bool) := ∏ j, √(prob (u j) (η j))

def Valid (u : J → ℝ) := ∀ j, |u j| ≤ 1/2

variable {u v : J → ℝ} {x y : ℝ}

theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

theorem prob_min (hx : |x| ≤ 1/2) (b : Bool) : 1/4 ≤ prob x b := by
  rw [abs_le] at hx
  cases b <;> simp [prob,sign] <;> linarith

theorem prob_pos (hx : |x| ≤ 1/2) (b : Bool) : 0 ≤ prob x b :=
  (by norm_num : (0:ℝ) ≤ 1/4).trans (prob_min hx b)

theorem prob_sum (x : ℝ) : ∑ b, prob x b = 1 := by simp [prob,sign]; ring

theorem prob_mean (x : ℝ) : ∑ b, prob x b * sign b = x := by
  simp [prob,sign]
  ring

theorem amp_sq (hu : Valid u) (η : J → Bool) :
    (amp u η)^2 = ∏ j, prob (u j) (η j) := by
  rw [amp,← prod_pow]
  exact prod_congr rfl fun j _ => sq_sqrt (prob_pos (hu j) _)

theorem amp_total (hu : Valid u) : ∑ η, (amp u η)^2 = 1 := by
  simp_rw [amp_sq hu]
  rw [← Fintype.prod_sum (fun j => prob (u j))]
  simp only [prob_sum,prod_const_one]

theorem first (hu : Valid u) (j : J) :
    ∑ η, (amp u η)^2 * sign (η j) = u j := by
  let f (k : J) (b : Bool) := prob (u k) b * if j = k then sign b else 1
  have h (η : J → Bool) : (amp u η)^2 * sign (η j) = ∏ k, f k (η k) := by
    simp only [amp_sq hu,f,prod_mul_distrib,Fintype.prod_ite_eq]
  simp_rw [h]
  rw [← Fintype.prod_sum f,prod_eq_single_of_mem j (mem_univ j)]
  · simp only [f,ite_true,prob_mean]
  intro k _ hk
  simp only [f,Ne.symm hk,ite_false,mul_one,prob_sum]

theorem second (hu : Valid u) {i j : J} (hij : i ≠ j) :
    ∑ η, (amp u η)^2 * (sign (η i) * sign (η j)) = u i * u j := by
  let f (k : J) (b : Bool) :=
    prob (u k) b * ((if i = k then sign b else 1) * (if j = k then sign b else 1))
  have h (η : J → Bool) :
      (amp u η)^2 * (sign (η i) * sign (η j)) = ∏ k, f k (η k) := by
    simp only [amp_sq hu,f,prod_mul_distrib,Fintype.prod_ite_eq]
  simp_rw [h]
  rw [← Fintype.prod_sum f,← mul_prod_erase _ _ (mem_univ i),
    prod_eq_single_of_mem j (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)]
  · simp only [f,hij,hij.symm,ite_true,ite_false,mul_one,one_mul,prob_mean]
  intro k hk hkj
  simp only [f,Ne.symm (mem_erase.mp hk).1,Ne.symm hkj,ite_false,mul_one,prob_sum]

theorem aggregate (hu : Valid u) (g : I ↪ J) {c : ℝ}
    (hc : ∀ j, |u j| ≤ c) (h : (Fintype.card I:ℝ)*c^2 ≤ 1) :
    ∑ η, (amp u η)^2 * (∑ k, sign (η (g k)))^2 ≤ 2*(Fintype.card I:ℝ) := by
  have hpair (i j : I) : ∑ η, (amp u η)^2 * (sign (η (g i)) * sign (η (g j))) ≤
      (if i=j then (1:ℝ) else 0) + c^2 := by
    by_cases he : i = j
    · subst j
      have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]
      simp only [hs,ite_true,mul_one,amp_total hu]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [second hu (g.injective.ne he),ite_eq_right he,zero_add,sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hc _) (hc _) (abs_nonneg _) ((abs_nonneg _).trans (hc (g i)))
  simp only [sq (∑ _ : I, _),sum_mul,mul_sum]
  rw [sum_comm]
  apply le_trans (b:=∑ i : I, ∑ j : I, ((if j=i then (1:ℝ) else 0) + c^2))
  refine sum_le_sum fun i _ => ?_
  · rw [sum_comm]
    exact sum_le_sum fun j _ => hpair j i
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

def overlap (x y : ℝ) := ∑ b, √(prob x b) * √(prob y b)

theorem sqrt_bound (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (b : Bool) :
    (√(prob x b) - √(prob y b))^2 ≤ (x-y)^2 := by
  have hh : 1 ≤ √(prob x b) + √(prob y b) :=
    (by norm_num : (1:ℝ) ≤ 1/2 + 1/2).trans (add_le_add
      (le_sqrt_of_sq_le (by linarith only [prob_min hx b]))
      (le_sqrt_of_sq_le (by linarith only [prob_min hy b])))
  have ht : 1 ≤ (√(prob x b)+√(prob y b))^2 := one_le_pow₀ hh
  refine (le_mul_of_one_le_right (sq_nonneg _) ht).trans ?_
  rw [← mul_pow,mul_comm _ (_+_),← sq_sub_sq,sq_sqrt (prob_pos hx b),sq_sqrt (prob_pos hy b)]
  cases b <;> simp only [prob,sign,Bool.false_eq_true,ite_true,ite_false] <;>
    nlinarith only [sq_nonneg (x-y)]

theorem overlap_bounds (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    0 ≤ overlap x y ∧ overlap x y ≤ 1 ∧ 1 - overlap x y ≤ (x-y)^2 := by
  refine ⟨sum_nonneg (fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)),?_⟩
  have h (b : Bool) : prob x b + prob y b - 2 * (√(prob x b) * √(prob y b)) =
      (√(prob x b) - √(prob y b))^2 := by
    rw [sub_sq,sq_sqrt (prob_pos hx b),sq_sqrt (prob_pos hy b)]
    ring
  have hu := sum_le_sum (s:=univ) fun b _ => (h b).trans_le (sqrt_bound hx hy b)
  have hl := sum_nonneg (s:=univ) fun b _ =>
    (sq_nonneg (√(prob x b)-√(prob y b))).trans_eq (h b).symm
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,prob_sum,sum_const,
    card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at hu hl
  unfold overlap
  constructor <;> linarith only [hu,hl]

omit [Fintype J] in
theorem overlap_prod (hu : Valid u) (hv : Valid v) (s : Finset J) :
    1 - ∏ j ∈ s, overlap (u j) (v j) ≤ ∑ j ∈ s, (u j - v j)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have h := overlap_bounds (hu j) (hv j)
    have hg := prod_le_one₀ (s:=s) (fun i _ => (overlap_bounds (hu i) (hv i)).1)
      (fun i _ => (overlap_bounds (hu i) (hv i)).2.1)
    linarith only [ih,h.2.2,mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr hg)]

theorem close (hu : Valid u) (hv : Valid v) :
    |(∑ η, amp u η * amp v η) - 1| ≤ ∑ j, (u j-v j)^2 := by
  have h : (∑ η, amp u η * amp v η) = ∏ j, overlap (u j) (v j) := by
    simp only [amp,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun j b => √(prob (u j) b) * √(prob (v j) b))).symm
  rw [h,abs_sub_comm,abs_of_nonneg]
  · exact overlap_prod hu hv _
  exact sub_nonneg.mpr (prod_le_one₀ (fun i _ => (overlap_bounds (hu i) (hv i)).1)
    (fun i _ => (overlap_bounds (hu i) (hv i)).2.1))

end Probe
end Hubbard

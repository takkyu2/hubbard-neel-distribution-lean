module

public import Hubbard.Mesh
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Polynomial
open scoped ComplexConjugate
namespace Hubbard.Sampling

def point (n j : ℕ) : ℂ := n+j
def bary (n : ℕ) (q : ℂ) (j : ℕ) :=
  (Lagrange.basis (Finset.range (n+1)) (point n) j).eval q

variable {n k : ℕ} {q : ℂ}

theorem point_inj (n : ℕ) : Function.Injective (point n) :=
  fun _ _ h => Nat.cast_injective (R:=ℂ) (add_left_cancel h)

theorem point_bound {i : ℕ} (hi : i ≤ n) :
    ‖point n i‖ ≤ 2*(n:ℝ) := by
  rw [point,two_mul]
  apply (norm_add_le ..).trans
  rw [Complex.norm_natCast,Complex.norm_natCast]
  gcongr

theorem width {s : Finset ℕ} (h : s.Nonempty) :
    s.card ≤ s.max' h - s.min' h + 1 := by
  have hh : s ⊆ Finset.Icc (s.min' h) (s.max' h) :=
    fun x hx => Finset.mem_Icc.mpr ⟨s.min'_le _ hx,s.le_max' _ hx⟩
  have he := Finset.card_le_card hh
  rw [Nat.card_Icc] at he
  omega

theorem point_diff {i j : ℕ} (h : i ≤ j) : ‖point n j-point n i‖ = ((j-i:ℕ):ℝ) := by
  rw [point,point,add_sub_add_left_eq_sub,← Nat.cast_sub h,Complex.norm_natCast]

theorem basis_bound {i j : ℕ} (hq : ‖q‖ ≤ n) (hj : j ≤ n)
    (hk : 0 < k) (h : (k:ℝ) ≤ ‖point n i-point n j‖) :
    ‖(Lagrange.basisDivisor (point n i) (point n j)).eval q‖ ≤ 3*(n:ℝ)/k := by
  rw [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,eval_C,norm_mul,
    norm_inv,mul_comm,← div_eq_mul_inv]
  have hp := (norm_sub_le q (point n j)).trans (add_le_add hq (point_bound hj))
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) h

theorem mono_match (hk : k ≤ n) :
    (∑ j ∈ Finset.range (n+1), bary n q j * point n j ^ k) = q^k := by
  have hd : (X^k : ℂ[X]).degree < ((Finset.range (n+1)).card : WithBot ℕ) := by
    rw [degree_X_pow,Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hk
  have he := congrArg (Polynomial.eval q) (Lagrange.eq_interpolate (point_inj n).injOn hd)
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] at he
  rw [he]
  exact Finset.sum_congr rfl fun i _ => mul_comm ..


theorem interp_bound (hq : ‖q‖ ≤ n) {s : Finset ℕ}
    (hs : s.card = k+1) (hn : ∀ i ∈ s, i ≤ n)
    (v : ℕ → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖(Lagrange.interpolate s (point n) v).eval q‖ ≤
      (6*(n:ℝ))^k / k.factorial := by
  induction k generalizing s with
  | zero =>
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    simpa [Lagrange.interpolate_singleton] using hv i
  | succ k ih =>
    have he := Finset.card_pos.mp (by omega : 0 < s.card)
    let i := s.min' he
    let j := s.max' he
    have hi : i ∈ s := s.min'_mem he
    have hj : j ∈ s := s.max'_mem he
    have hw : k+1 ≤ j-i := by unfold i j; have := width he; omega
    have hd : ((k+1:ℕ):ℝ) ≤ ‖point n j-point n i‖ := by
      rw [point_diff (by omega : i ≤ j)]
      exact_mod_cast hw
    have ht := basis_bound hq (hn _ hi) (by omega) hd
    rw [norm_sub_rev] at hd
    have hu := basis_bound hq (hn _ hj) (by omega) hd
    have hy (l) (hl : l ∈ s) := ih (s:=s.erase l) (by rw [Finset.card_erase_of_mem hl,hs]; omega)
      (fun m hm => hn _ (Finset.mem_erase.mp hm).2)
    rw [Lagrange.interpolate_eq_add_interpolate_erase v (point_inj n).injOn hi hj (by omega),
      eval_add,eval_mul,eval_mul]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add
      (mul_le_mul (hy j hj) hu (norm_nonneg _) (by positivity))
      (mul_le_mul (hy i hi) ht (norm_nonneg _) (by positivity))).trans_eq ?_
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
    ring

def align (z : ℂ) := conj z / ‖z‖

theorem norm_align (z : ℂ) : ‖align z‖ ≤ 1 := by
  rw [align,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact div_self_le_one _

theorem align_eq (z : ℂ) : align z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hh : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [align,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,pow_two,mul_div_cancel_right₀ _ hh]

theorem variation (hq : ‖q‖ ≤ n) :
    (∑ j ∈ Finset.range (n+1), ‖bary n q j‖) ≤ Real.exp (6*n) := by
  let v (i : ℕ) := align (bary n q i)
  have h := interp_bound (k:=n) hq (Finset.card_range (n+1))
    (fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp hi)) v (fun _ => norm_align _)
  have hn : 0 ≤ ∑ j ∈ Finset.range (n+1), ‖bary n q j‖ := by positivity
  have he : (Lagrange.interpolate (Finset.range (n+1)) (point n) v).eval q =
      ((∑ j ∈ Finset.range (n+1), ‖bary n q j‖:ℝ):ℂ) := by
    rw [Lagrange.interpolate_apply,eval_finsetSum,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul,eval_C]; exact align_eq _
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at h
  exact h.trans (Real.pow_div_factorial_le_exp _ (by positivity) n)


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {R B r : ℝ} {I : Type} {s : Finset I}

theorem next (h : Mesh.Disk f R B) (hR : 0 < R) :
    ∃ g : ℂ → E, Mesh.Disk g R (2*B/R) ∧ ∀ z, z • g z = f z - f 0 := by
  have hh : Mesh.Disk (fun z => f z - f 0) R (2*B) := by
    refine ⟨h.entire.sub_const _,fun z hz => ?_⟩
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (h.bound z hz) (h.bound 0 (by simpa)))
  refine ⟨_,hh.divide hR (by simp),fun z => ?_⟩
  simpa using sub_smul_dslope (fun w => f w - f 0) 0 z

theorem cancel (h : Mesh.Disk f R B) (hq : ‖q‖ ≤ r) (hr : r < R)
    {v c : I → ℂ} (hv : ∀ i ∈ s, ‖v i‖ ≤ r) {a : ℂ}
    (hc : ∀ j < k, (∑ i ∈ s, c i * v i^j) = a*q^j) :
    ‖a • f q - ∑ i ∈ s, c i • f (v i)‖ ≤
      (‖a‖+∑ i ∈ s, ‖c i‖)*B*(2*r/R)^k := by
  have h0 := (norm_nonneg q).trans hq
  have hR := h0.trans_lt hr
  have hB := (norm_nonneg _).trans (h.bound q (hq.trans_lt hr))
  induction k generalizing a c f B with
  | zero =>
    rw [pow_zero,mul_one,add_mul,Finset.sum_mul]
    apply (norm_sub_le ..).trans
    refine add_le_add ?_ ((norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_))
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h.bound _ (hq.trans_lt hr)) (norm_nonneg _)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h.bound _ ((hv i hi).trans_lt hr)) (norm_nonneg _)
  | succ k ih =>
    obtain ⟨g,hg,he⟩ := next h hR
    have h1 : (∑ i ∈ s, c i) = a := by simpa using hc 0 (by omega)
    have hc' (j) (hj : j < k) : (∑ i ∈ s, c i*v i * v i^j) = a*q*q^j := by
      simpa only [pow_succ',← mul_assoc] using hc (j+1) (by omega)
    have hi := ih hg (a:=a*q) (c:=fun i => c i*v i) hc' (by positivity)
    simp only [mul_smul,he,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h1,
      sub_sub_sub_cancel_right] at hi
    apply hi.trans
    have hh : ‖a*q‖ + ∑ i ∈ s, ‖c i*v i‖ ≤ (‖a‖+∑ i ∈ s, ‖c i‖)*r := by
      rw [add_mul,Finset.sum_mul,norm_mul]
      refine add_le_add (by gcongr) (Finset.sum_le_sum fun i h => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv i h) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ 2*B/R)) (by positivity : 0 ≤ (2*r/R)^k)).trans_eq ?_
    rw [pow_succ]
    ring


def sample (n : ℕ) (τ : ℝ) (j : ℕ) : ℝ := (n+j:ℝ)*(τ/n)
def coeff (n : ℕ) (z : ℂ) (j : ℕ) := bary n (n*z) j

theorem sample_mem {τ : ℝ} (hn : 0 < n) (ht : 0 ≤ τ) {j : ℕ} (hj : j ≤ n) :
    sample n τ j ∈ Set.Icc τ (2*τ) := by
  have he : (n:ℝ)*(τ/n) = τ := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  constructor
  · rw [sample,add_mul,he]
    exact le_add_of_nonneg_right (by positivity)
  rw [sample,add_mul,he,two_mul τ]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ n)
    (by positivity : 0 ≤ τ/n)).trans_eq he)

theorem coeff_sum (hq : ‖q‖ ≤ 1) :
    (∑ j ∈ Finset.range (n+1), ‖coeff n q j‖) ≤ Real.exp (6*n) := by
  apply variation
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) hq

theorem exact_power {τ : ℝ} (hn : 0 < n) (hk : k ≤ n) :
    (∑ j ∈ Finset.range (n+1), coeff n q j * ((sample n τ j:ℝ):ℂ)^k) =
      (q*τ)^k := by
  have ha (j) : (sample n τ j:ℂ) = point n j * ((τ:ℂ)/n) := by simp [sample,point]
  simp only [coeff,ha,mul_pow,← mul_assoc,← Finset.sum_mul,mono_match hk]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← mul_pow,← mul_pow,show (n:ℂ)*q*(τ/n) = q*τ by field_simp,mul_pow]

theorem approximate {τ : ℝ} (h : Mesh.Disk f R B)
    (hn : 0 < n) (hq : ‖q‖ ≤ 1) (ht : 0 ≤ τ) (hr : 2*τ < R) :
    ‖f (q*τ) - ∑ j ∈ Finset.range (n+1), coeff n q j • f (sample n τ j)‖ ≤
      (1+Real.exp (6*n))*B*(4*τ/R)^(n+1) := by
  have hz : ‖q*τ‖ ≤ 2*τ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (hq.trans (by norm_num)) ht
  have hv (j) (hj : j ∈ Finset.range (n+1)) : ‖(sample n τ j:ℂ)‖ ≤ 2*τ := by
    have hs := sample_mem hn ht (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ht.trans hs.1)]
    exact hs.2
  have hh := cancel (k:=n+1) (a:=1) (s:=Finset.range (n+1)) (c:=coeff n q) h hz hr hv
    (fun _ hk => by rw [one_mul]; exact exact_power hn (Nat.le_of_lt_succ hk))
  rw [one_smul,norm_one,show 2*(2*τ)=4*τ by ring] at hh
  have hB := (norm_nonneg _).trans (h.bound _ (hz.trans_lt hr))
  have hR := (norm_nonneg _).trans_lt (hz.trans_lt hr)
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (coeff_sum hq)) hB) (by positivity))

end Hubbard.Sampling

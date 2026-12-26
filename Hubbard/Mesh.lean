module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Tactic
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
noncomputable section
open Classical Filter Topology Metric

namespace Hubbard.Mesh
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {f : ℂ → E} {R B : ℝ}

structure Disk (f : ℂ → E) (R B : ℝ) : Prop where
  entire : Differentiable ℂ f
  bound : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ B

omit [CompleteSpace E] in
theorem Disk.limit (h : Disk f R B) :
    Tendsto (fun x : ℝ => f x) (𝓝[≠] (0:ℝ)) (𝓝 (f 0)) := by
  have hh := (h.entire.continuous.comp Complex.continuous_ofReal).continuousAt (x:=0)
  simpa only [ContinuousWithinAt,Function.comp_def,Complex.ofReal_zero] using hh.continuousWithinAt
    (s:=({0}ᶜ : Set ℝ))

theorem Disk.divide (h : Disk f R B) (_hr : 0 < R) (h0 : f 0 = 0) :
    Disk (dslope f 0) R (B/R) := by
  constructor
  · rw [← differentiableOn_univ,Complex.differentiableOn_dslope (Filter.univ_mem)]
    exact h.entire.differentiableOn
  intro z hz
  refine Complex.norm_dslope_le_div_of_mapsTo_ball h.entire.differentiableOn ?_ (by simpa using hz)
  intro y hy
  simpa [h0] using h.bound _ (by simpa using hy : ‖y‖ < R)

theorem Disk.cancel {g : ℝ → E} {A : E} (hr : 0 < R)
    (hg : Tendsto g (𝓝[≠] 0) (𝓝 A)) (k : ℕ) (h : Disk f R B)
    (he : ∀ x : ℝ, x ≠ 0 → f x = (x:ℂ)^k • g x) :
    ∃ H : ℂ → E, Disk H R (B/R^k) ∧ H 0 = A ∧ ∀ x : ℝ, x ≠ 0 → H x = g x := by
  induction k generalizing f B with
  | zero =>
    simp only [pow_zero,one_smul] at he
    refine ⟨f,by simpa using h,?_,he⟩
    exact tendsto_nhds_unique h.limit (hg.congr' (EventuallyEq.symm
      (show (fun x : ℝ => f x) =ᶠ[𝓝[≠] 0] g from
        (eventually_mem_nhdsWithin.mono fun x hx => he x hx))))
  | succ k ih =>
    have hz : f 0 = 0 := by
      have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] 0) (𝓝 (0:ℂ)) := by
        simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s:=({0}ᶜ : Set ℝ)))
      have hh := (ht.pow (k+1)).smul hg
      simp only [zero_pow (Nat.succ_ne_zero k),zero_smul] at hh
      exact tendsto_nhds_unique h.limit (hh.congr'
        (eventually_mem_nhdsWithin.mono fun x hx => (he x hx).symm))
    rw [pow_succ',← div_div]
    apply ih (h.divide hr hz)
    intro x hx
    have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    rw [dslope_of_ne _ hx',slope_def_module,he x hx,hz,sub_zero,sub_zero,
      pow_succ',← mul_smul,inv_mul_cancel_left₀ hx']

omit [CompleteSpace E] in
theorem Disk.shift (h : Disk f R B) {d : ℝ} {s : ℂ} (hs : ‖s‖ < d) :
    Disk (fwdDiff s f) (R-d) (2*B/d*‖s‖) := by
  constructor
  · exact (h.entire.comp (differentiable_id.add_const s)).sub h.entire
  intro z hz
  by_cases h0 : s = 0
  · simp [fwdDiff,h0]
  have hh : Set.MapsTo f (ball z d) (closedBall (f z) (2*B)) := by
    intro y hy
    have hy' := mem_ball.mp hy
    have hb : ‖y‖ < R := by linarith [norm_le_norm_sub_add y z,dist_eq_norm y z]
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.bound y hb) (h.bound z (by linarith [norm_nonneg s])))
  have hd := Complex.norm_dslope_le_div_of_mapsTo_ball h.entire.differentiableOn hh
    (show z+s ∈ ball z d by simpa [mem_ball,dist_eq_norm] using hs)
  rw [dslope_of_ne _ (by simpa using h0 : z+s ≠ z),slope_def_module,add_sub_cancel_left,
    norm_smul,norm_inv] at hd
  rw [fwdDiff,mul_comm _ ‖s‖]
  exact (inv_mul_le_iff₀ (norm_pos_iff.mpr h0)).mp hd

omit [CompleteSpace E] in
theorem Disk.delta (h : Disk f R B) {d : ℝ} {s : ℂ} (hs : ‖s‖ < d) (n : ℕ) :
    Disk ((fwdDiff s)^[n] f) (R-n*d) (B*(2*‖s‖/d)^n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,← sub_sub,pow_succ,
      show B*((2*‖s‖/d)^n*(2*‖s‖/d)) = 2*(B*(2*‖s‖/d)^n)/d*‖s‖ by ring]
    exact ih.shift hs

def weight (n j : ℕ) : ℤ := -((-1)^n * ((-1)^(n-(j+1)) * n.choose (j+1)))

theorem weight_abs (n j : ℕ) : |weight n j| = n.choose (j+1) := by
  simp [weight,abs_mul,abs_pow]

theorem total (n : ℕ) : ∑ j : Fin n, |(weight n j:ℝ)| ≤ 2^n := by
  simp_rw [← Int.cast_abs,weight_abs,Int.cast_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose (j+1):ℝ)) n]
  have h := Nat.sum_range_choose n
  rw [Finset.sum_range_succ',Nat.choose_zero_right] at h
  exact_mod_cast le_of_eq_of_le (rfl : ∑ j ∈ Finset.range n, n.choose (j+1) = _)
    ((Nat.le_add_right _ 1).trans_eq h)

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem expansion (f : ℂ → E) (s : ℂ) (n : ℕ) :
    f 0 - ∑ j : Fin n, weight n j • f (((j:ℕ)+1) • s) =
      ((-1:ℤ)^n) • ((fwdDiff s)^[n] f 0) := by
  rw [fwdDiff_iter_eq_sum_shift,Finset.sum_range_succ',smul_add,Finset.smul_sum]
  simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,zero_add,zero_smul,
    ← mul_smul,← mul_pow,neg_mul_neg,one_pow,one_smul]
  rw [Fin.sum_univ_eq_sum_range (fun j => weight n j • f ((j+1) • s)) n,add_comm]
  simp only [weight,neg_smul,Finset.sum_neg_distrib,sub_neg_eq_add]

def point (j : ℕ) (τ : ℝ) := ((j:ℝ)+1)*τ

theorem point_lower {τ : ℝ} (ht : 0 ≤ τ) (j : ℕ) : τ ≤ point j τ := by
  unfold point
  nlinarith [show (0:ℝ) ≤ j by positivity]

theorem point_upper {n : ℕ} {τ : ℝ} (ht : 0 ≤ τ) (j : Fin n) : point j τ ≤ n*τ := by
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt : (j:ℝ)+1 ≤ n) ht

omit [CompleteSpace E] in
theorem Disk.extrapolate (h : Disk f R B) {d τ : ℝ} (ht : 0 < τ) (hd : τ < d)
    {n : ℕ} (hr : (n:ℝ)*d < R) :
    ‖f 0 - ∑ j : Fin n, weight n j • f (point j τ)‖ ≤ B * (2*τ/d)^n := by
  have hs : ‖(τ:ℂ)‖ = τ := by rw [Complex.norm_real,Real.norm_of_nonneg ht.le]
  have hh := (h.delta (show ‖(τ:ℂ)‖ < d by rwa [hs]) n).bound 0 (by simpa)
  have he := congrArg norm (expansion f (τ:ℂ) n)
  have hn (y : E) : ‖((-1:ℤ)^n) • y‖ = ‖y‖ := by
    rw [← Int.cast_smul_eq_zsmul ℂ]
    simp [norm_smul]
  rw [hn] at he
  simp only [point,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at he ⊢
  rw [hs] at hh
  rwa [he]

theorem recover {g : ℝ → E} {A : E} (hr : 0 < R)
    (hg : Tendsto g (𝓝[≠] 0) (𝓝 A)) (k : ℕ) (h : Disk f R B)
    (he : ∀ x : ℝ, x ≠ 0 → f x = (x:ℂ)^k • g x)
    {d τ : ℝ} (ht : 0 < τ) (hd : τ < d) {n : ℕ} (hn : (n:ℝ)*d < R) :
    ‖A - ∑ j : Fin n, weight n j • g (point j τ)‖ ≤ B / R^k * (2*τ/d)^n := by
  obtain ⟨H,hH,h0,hg⟩ := h.cancel hr hg k he
  have hh := hH.extrapolate ht hd hn
  rwa [h0,Finset.sum_congr (s₂:=(Finset.univ : Finset (Fin n))) rfl (fun j _ => congrArg
    (fun x => weight n j • x) (hg _ (ht.trans_le (point_lower ht.le j)).ne'))] at hh

end Hubbard.Mesh

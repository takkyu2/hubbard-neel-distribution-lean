module

public import Hubbard.AtomCost

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B]



open Circuit
variable {J : Type} {P : J → (S → B) →L[ℂ] (S → B)} {d : ℕ}
    {A D : S → B} {b c : ℝ}
variable [Fintype J]
    {f g : ℝ → S → B} {T K : ℝ}

omit [Fintype J] in
theorem Cost.improve (h0 : Cost P d (f 0) 1)
    (hd : ∀ t : ℝ, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 T, ∀ a : ℝ, 0 ≤ a → Cost P d (f t) a → Cost P d (g t) (a*b))
    (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hf : ∀ t ∈ Icc 0 T, Cost P d (f t) ((1+K)*Real.exp (2*b*t)))
    (t : ℝ) (ht : t ∈ Icc 0 T) : Cost P d (f t) ((1+K/2)*Real.exp (2*b*t)) := by
  intro φ k hk hp
  let B' (x : ℝ) := k*((1+K)*Real.exp (2*b*x)*b)
  let B0 (x : ℝ) := k*(1 + (1+K)/2*(Real.exp (2*b*x)-1))
  have hφ (a : ℝ) : HasDerivAt (fun y => φ (f y)) (φ (g a)) a := by
    exact (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a (hd a)
  have hB (x : ℝ) : HasDerivAt B0 (B' x) x := by
    have hh := ((((((hasDerivAt_id' x).const_mul (2*b)).exp).sub_const 1).const_mul
      ((1+K)/2)).const_add 1).const_mul k
    unfold B0 B'
    convert hh using 1
    ring
  have init : ‖φ (f 0)‖ ≤ B0 0 := by simpa [B0] using h0 φ _ hk hp
  have hv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (continuous_iff_continuousAt.mpr (fun x => (hφ x).continuousAt)).continuousOn
    (fun x _ => (hφ x).hasDerivWithinAt) init hB
    (fun x hx => hg x (Ico_subset_Icc_self hx) _ (by positivity)
      (hf _ (Ico_subset_Icc_self hx)) φ k hk hp) ht
  refine hv.trans ?_
  unfold B0
  apply mul_le_mul_of_nonneg_left _ hk
  nlinarith [Real.one_le_exp_iff.mpr (show 0 ≤ 2*b*t by have := ht.1; positivity)]


theorem Cost.gronwall (h0 : Cost P d (f 0) 1)
    (hd : ∀ t : ℝ, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc 0 T, ∀ a : ℝ, 0 ≤ a → Cost P d (f t) a → Cost P d (g t) (a*b))
    (hb : 0 ≤ b) (hT : 0 ≤ T) : Cost P d (f T) (Real.exp (2*b*T)) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    hc.norm.continuousOn
  let K := 8^(Fintype.card J + d + 1)*‖f x‖
  have hK : 0 ≤ K := by unfold K; positivity
  have ha (n : ℕ) : ∀ t ∈ Icc 0 T, Cost P d (f t)
      ((1+K*(1/2:ℝ)^n)*Real.exp (2*b*t)) := by
    induction n with
    | zero =>
      intro t ht
      have hh : ‖f t‖ ≤ ‖f x‖ := hx ht
      apply (Cost.coarse P d _).mono
      rw [pow_zero,mul_one]
      apply le_trans _ (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp_iff.mpr (by have := ht.1; positivity)))
      exact le_trans (by unfold K; gcongr : _ ≤ K) (le_add_of_nonneg_left zero_le_one)
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
      exact Cost.improve h0 hd hg hb (by positivity) ih
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hr := ((ht.const_mul K).const_add 1).mul_const (Real.exp (2*b*T))
  simp only [mul_zero,add_zero,one_mul] at hr
  exact Cost.limit (Eventually.of_forall fun n => ha n _ (right_mem_Icc.mpr hT))
    tendsto_const_nhds hr



variable [CompleteSpace B] [NormOneClass B]

theorem Cost.rotate (h0 : f 0 = 1) {W : S → B}
    (hd : ∀ t : ℝ, HasDerivAt f ((W+g t)*f t) t)
    (hw : ∀ t : ℝ, Cost P d (U W t) 1)
    (hg : ∀ t ∈ Icc 0 T, Cost P d (g t) b)
    (hb : 0 ≤ b) (hT : 0 ≤ T) : Cost P d (f T) (Real.exp (2*b*T)) := by
  let V (a : ℝ) := U W (-a)
  let F (a : ℝ) := V a*f a
  have hv (a : ℝ) : Cost P d (V a) 1 := by simpa [V] using hw (-a)
  have he (a : ℝ) : (U W a)*V a = 1 := by
    dsimp only [V]
    rw [← U_add,add_neg_cancel,U_zero]
  have hV (a : ℝ) : HasDerivAt V (-(V a*W)) a := by
    have hh := (Motion.deriv W (-(a:ℂ))).scomp a ((hasDerivAt_id' a).ofReal_comp.neg)
    simpa only [Function.comp_def,neg_smul,Complex.ofReal_one,one_smul,Pi.neg_apply,V] using! hh
  have hD (a : ℝ) : HasDerivAt F (V a*g a*U W a*F a) a := by
    have hh := (hV a).mul (hd a)
    have hm : V a*g a*U W a*F a = V a*g a*f a := by
      dsimp only [F]
      rw [← mul_assoc, mul_assoc (V a*g a),he,mul_one]
    rw [hm]
    convert hh using 1
    rw [neg_mul,add_mul,mul_add,← mul_assoc,← mul_assoc,← add_assoc,neg_add_cancel,zero_add]
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) (a : ℝ) (_ : 0 ≤ a) (ha : Cost P d (F t) a) :
      Cost P d (V t*g t*U W t*F t) (a*b) := by
    simpa only [one_mul,mul_one,mul_comm b] using
      (((hv t).mul (hg t ht) zero_le_one).mul (hw t) (by positivity)).mul ha (by positivity)
  have hF := Cost.gronwall (f:=F) (P:=P) (d:=d) (by simp [F,V,h0,U_zero,Cost.one])
    hD hG hb hT
  have hh := (hw T).mul hF zero_le_one
  dsimp only [F] at hh
  rwa [← mul_assoc,he,one_mul,one_mul] at hh


theorem Cost.exponential {W : S → B} (hw : ∀ t : ℝ, Cost P d (U W t) 1)
    (hg : Cost P d A b) (hb : 0 ≤ b) : Cost P d (exp (W+A)) (Real.exp (2*b)) := by
  have hd (a : ℝ) : HasDerivAt (fun t : ℝ => U (W+A) t) ((W+A)*U (W+A) a) a := by
    have hh := (Motion.deriv (W+A) a).scomp a (hasDerivAt_id' a).ofReal_comp
    rw [← (U_comm (Commute.refl (W+A)) a).eq]
    simpa only [Function.comp_def,Complex.ofReal_one,one_smul] using! hh
  have he := Cost.rotate (f:=fun t : ℝ => U (W+A) t) (g:=fun _ => A)
    (by simp [U_zero]) hd hw (fun _ _ => hg) hb (T:=1) zero_le_one
  simpa only [U,Complex.ofReal_one,one_smul,mul_one] using he

end Hubbard.Flip

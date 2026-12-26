module

public import Hubbard.PhaseBudget

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {Y : Finset X} {b σ : ℝ} {f : D → X → ℝ}
variable {g : D → ℂ} {A : ℝ}

/-- A finite superposition obeying both the total and individual constraints. -/
def Limited (Y : Finset X) (f : D → X → ℝ) (b R A : ℝ) (g : D → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (v : J → Freq Y b) (c : J → ℂ),
    (∀ i, (v i).val.2 ≤ R) ∧ ∑ i, ‖c i‖ ≤ A ∧ g = fun t => ∑ i, c i * value f (v i) t

theorem trunc_tail {J : Type} (v : J → Freq Y b) (c : J → ℂ) (s : Finset J)
    (hs : ∀ i ∈ s, R < (v i).val.2) (hσ : 0 ≤ σ) (hR : 0 ≤ R)
    (h : ∑ i ∈ s, ‖c i‖ * price σ (v i) ≤ A) (t : D) :
    ‖∑ i ∈ s, c i * value f (v i) t‖ ≤ A / cost σ R := by
  apply (le_div_iff₀ (by unfold cost;positivity)).mpr
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by unfold cost;positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun i hi => ?_).trans h
  rw [norm_mul,(law hσ f).unit,mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hR (hs i hi).le order_pos.le) hσ)) (norm_nonneg _)

theorem Envelope.truncate (hg : Envelope (value (Y:=Y) (b:=b) f) (price σ) g A)
    (hσ : 0 ≤ σ) (hR : 0 ≤ R) :
    ∃ h, Limited Y f b R A h ∧ ∀ t, ‖g t - h t‖ ≤ A / cost σ R := by
  obtain ⟨J,F,v,c,hc,rfl⟩ := hg
  have hv (s : Finset J) : ∑ i ∈ s, ‖c i‖ * price σ (v i) ≤ A :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ =>
      mul_nonneg (norm_nonneg _) (zero_le_one.trans ((law hσ f).lower (v i))))).trans hc
  let p := fun i => (v i).val.2 ≤ R
  let s := univ.filter p
  refine ⟨fun t => ∑ i ∈ s, c i * value f (v i) t,⟨s,inferInstance,
    fun i => v i.val,fun i => c i.val,fun i => (mem_filter.mp i.property).2,?_,?_⟩,?_⟩
  · refine (sum_attach s (fun i => ‖c i‖)).trans_le ?_
    exact (sum_le_sum (s:=s) fun i _ => le_mul_of_one_le_right (norm_nonneg (c i))
      ((law hσ f).lower (v i))).trans (hv s)
  · exact funext fun t => (sum_attach s (fun i => c i * value f (v i) t)).symm
  intro t
  change ‖(∑ i, c i * value f (v i) t) - ∑ i ∈ s, c i * value f (v i) t‖ ≤ _
  rw [← sum_filter_add_sum_filter_not univ p,add_sub_cancel_left]
  exact trunc_tail v c _ (fun i hi => lt_of_not_ge (mem_filter.mp hi).2) hσ hR (hv _) t

theorem Wiener.truncate (hg : Wiener (value (Y:=Y) (b:=b) f) (price σ) g A)
    (hσ : 0 ≤ σ) (hR : 0 ≤ R) :
    ∃ h, Limited Y f b R A h ∧ ∀ t, ‖g t - h t‖ ≤
      (A+1) * Real.exp (-(σ * R^order)) := by
  obtain ⟨f',hf,he⟩ := hg.finite (show 0 < 1 / cost σ R by unfold cost;positivity)
  obtain ⟨h,hh,ht⟩ := hf.truncate hσ hR
  refine ⟨h,hh,fun t => ?_⟩
  have hx := (norm_sub_le_norm_sub_add_norm_sub (g t) (f' t) (h t)).trans (add_le_add (he t) (ht t))
  rw [← add_div,add_comm,div_eq_mul_inv,cost,← Real.exp_neg] at hx
  exact hx

theorem Limited.bound (h : Limited Y f b R A g) (t : D) : ‖g t‖ ≤ A := by
  obtain ⟨J,F,v,c,_,hc,rfl⟩ := h
  apply le_trans (norm_sum_le _ _)
  simpa only [norm_mul,value,norm_exp_ofReal_mul_I,mul_one] using hc

end Hubbard.Trig

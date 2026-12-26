module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Set
namespace Hubbard.ChargeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b d M C : ℝ} {f g : ℝ → E} {B B' : ℝ → ℝ}

theorem forward (hf : ∀ t ∈ Icc a b, HasDerivAt f (d • f t + g t) t)
    (hB : ∀ t, HasDerivAt B (B' t) t)
    (h₀ : ‖f a‖ ≤ B a) (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ B' t - d * B t) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ B t := by
  let w (t : ℝ) := Real.exp (-d*t)
  have hw (t) : HasDerivAt w (w t * -d) t := by
    simpa [w] using ((hasDerivAt_id' t).const_mul (-d)).exp
  have hp (t) : 0 < w t := Real.exp_pos _
  have hv (t) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s => w s • f s) (w t • g t) t := by
    convert (hw t).smul (hf t ht) using 1
    module
  have hβ (t) : HasDerivAt (fun s => w s * B s) (w t * (B' t - d*B t)) t := by
    convert (hw t).mul (hB t) using 1
    ring
  have hs (t) : ‖w t • f t‖ = w t * ‖f t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hp _)]
  intro t ht
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a:=a) (b:=b) (B:=fun s => w s * B s) (B':=fun s => w s * (B' s - d*B s))
    (f:=fun s => w s • f s) (f':=fun s => w s • g s)
    (fun s h => (hv s h).continuousAt.continuousWithinAt)
    (fun s h => (hv s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    ((hs a).trans_le (mul_le_mul_of_nonneg_left h₀ (hp _).le)) hβ
    (fun s h => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hp _)]
      exact mul_le_mul_of_nonneg_left (hg s (Ico_subset_Icc_self h)) (hp _).le) ht
  rw [hs] at h
  exact le_of_mul_le_mul_left h (hp t)

theorem backward (hf : ∀ t ∈ Icc a b, HasDerivAt f (d • f t + g t) t)
    (hB : ∀ t, HasDerivAt B (B' t) t)
    (h₀ : ‖f b‖ ≤ B b) (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ d * B t - B' t) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ B t := by
  have hr (s) (hs : s ∈ Icc (-b) (-a)) : -s ∈ Icc a b := by
    exact ⟨le_neg.mpr hs.2,neg_le.mp hs.1⟩
  have h' := forward (a:=-b) (b:=-a) (d:=-d) (f:=fun s => f (-s)) (g:=fun s => -g (-s))
    (B:=fun s => B (-s)) (B':=fun s => -B' (-s)) (by
      intro s hs
      simpa [Function.comp_def,neg_smul,neg_add] using (hf _ (hr _ hs)).scomp s (hasDerivAt_id' s).neg)
    (fun s => by simpa [Function.comp_def] using (hB _).comp s (hasDerivAt_id' s).neg)
    (by simpa using h₀) (by
      intro s hs
      rw [norm_neg]
      exact (hg _ (hr _ hs)).trans_eq (by ring))
  intro t ht
  simpa using h' (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩

def cap (M C t : ℝ) := M * Real.exp (-t/4) + C

theorem cap_deriv (M C t : ℝ) :
    HasDerivAt (cap M C) (-(M * Real.exp (-t/4))/4) t := by
  convert (((((hasDerivAt_id' t).neg.div_const 4).exp).const_mul M).add_const C) using 1
  · rfl
  · simp only [Pi.neg_apply];ring

theorem cap_nonneg (hM : 0 ≤ M) (hC : 0 ≤ C) (t : ℝ) : 0 ≤ cap M C t :=
  add_nonneg (mul_nonneg hM (Real.exp_pos _).le) hC

theorem enclose (hd : 1/2 ≤ |d|) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (d • f t + g t) t)
    (ha : d < 0 → ‖f a‖ ≤ cap M C a) (hb : 0 ≤ d → ‖f b‖ ≤ cap M C b)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ cap M C t / 4) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ cap M C t := by
  by_cases h : d < 0
  · rw [abs_of_neg h] at hd
    refine forward hf (cap_deriv _ _) (ha h) ?_
    intro t ht
    have hm := mul_le_mul_of_nonneg_right hd (cap_nonneg hM hC t)
    specialize hg t ht
    unfold cap at *
    linarith only [hC,hm,hg]
  have h' := le_of_not_gt h
  rw [abs_of_nonneg h'] at hd
  refine backward hf (cap_deriv _ _) (hb h') ?_
  intro t ht
  have hm := mul_le_mul_of_nonneg_right hd (cap_nonneg hM hC t)
  specialize hg t ht
  unfold cap at *
  linarith only [hm,hg,mul_nonneg hM (Real.exp_pos (-t/4)).le,hC]

end Hubbard.ChargeFlow

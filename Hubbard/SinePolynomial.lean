module

public import Hubbard.AffineBlur

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {a δ : ℝ} {U : Finset ℕ} {s : Finset ℤ} {j : ℕ}
variable {c : ℤ → ℂ} {t : ℝ} {z w : ℂ}

/-- A finite trigonometric polynomial with no specified bound. -/
def FiniteSum (f : ℝ → ℂ) : Prop := ∃ M, Envelope wave (tariff 0) f M

theorem single_wave (k : ℤ) : FiniteSum (wave k) :=
  ⟨tariff 0 k,Unit,inferInstance,fun _ => k,fun _ => 1,by simp,by simp⟩

theorem finite_sin : FiniteSum (fun t => (Real.sin t:ℂ)) := by
  obtain ⟨A,ha⟩ := single_wave (-1)
  obtain ⟨B,hb⟩ := single_wave 1
  have hh := (ha.sub hb).scale (I/2)
  refine ⟨‖I/2‖*(A+B),?_⟩
  convert hh using 1
  funext t
  rw [ofReal_sin,Complex.sin]
  simp [wave]
  ring

theorem polynomial_sin (p : Polynomial ℝ) :
    FiniteSum (fun t => Complex.ofReal (p.eval (Real.sin t))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,ha⟩ := hp
    obtain ⟨B,hb⟩ := hq
    exact ⟨A+B,by simpa only [Polynomial.eval_add,ofReal_add] using ha.add hb⟩
  | monomial n a =>
    obtain ⟨A,ha⟩ := finite_sin
    exact ⟨‖(a:ℂ)‖*A^n,by simpa only [Polynomial.eval_monomial,ofReal_mul,ofReal_pow] using
      (ha.pow (wave_law le_rfl) n).scale (a:ℂ)⟩

theorem affine_sin (p : Polynomial ℝ) (z w : ℂ) :
    ∃ s c, synth s c = fun t => z + w * Complex.ofReal (p.eval (Real.sin t)) := by
  obtain ⟨A,ha⟩ := polynomial_sin p
  have hh := ((wave_law le_rfl).const z).add (ha.scale w)
  obtain ⟨s,c,h,_⟩ := hh.collapse (wave_law le_rfl)
  exact ⟨s,c,h.symm⟩

/-- Approximation after parametrizing by sin. There is no bound on the
degree of this auxiliary approximant. -/
theorem approximate (f : ℝ → ℝ) (hf : Continuous f) (z w : ℂ) (hd : 0 < δ) :
    ∃ s c, ∀ t : ℝ, ‖synth s c t - (z + w * (f (Real.arcsin (Real.sin t)):ℂ))‖ ≤ δ := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => f (Real.arcsin x)) (hf.comp Real.continuous_arcsin).continuousOn
    (δ/(‖w‖+1)) (by positivity)
  obtain ⟨s,c,he⟩ := affine_sin p z w
  refine ⟨s,c,fun t => ?_⟩
  rw [he,add_sub_add_left_eq_sub,← mul_sub,norm_mul,← ofReal_sub,norm_real,Real.norm_eq_abs]
  have hv := (lt_div_iff₀ (by positivity : 0 < ‖w‖+1)).mp
    (hp (Real.sin t) ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans hv.le

theorem synth_add (s u : Finset ℤ) (c d : ℤ → ℂ) :
    ∃ v e, synth v e = fun t => synth s c t + synth u d t := by
  have h₁ := Envelope.of_sum (χ:=wave) (w:=tariff 0) s id c le_rfl
  have h₂ := Envelope.of_sum (χ:=wave) (w:=tariff 0) u id d le_rfl
  obtain ⟨v,e,h,_⟩ := (h₁.add h₂).collapse (wave_law le_rfl)
  exact ⟨v,e,h.symm⟩

theorem approximate_complex (f : ℝ → ℂ) (hf : Continuous f) (hd : 0 < δ) :
    ∃ s c, ∀ t : ℝ, ‖synth s c t - f (Real.arcsin (Real.sin t))‖ ≤ δ := by
  obtain ⟨s,c,hc⟩ := approximate (fun t => (f t).re) (by fun_prop) 0 1 (show 0 < δ/2 by positivity)
  obtain ⟨u,d,hd⟩ := approximate (fun t => (f t).im) (by fun_prop) 0 I (show 0 < δ/2 by positivity)
  obtain ⟨v,e,he⟩ := synth_add s u c d
  refine ⟨v,e,fun t => ?_⟩
  have hh := (norm_add_le _ _).trans (add_le_add (hc t) (hd t))
  rw [he]
  simpa only [zero_add,one_mul,mul_comm I,sub_add_sub_comm,re_add_im,add_halves] using hh

end Hubbard.Trig

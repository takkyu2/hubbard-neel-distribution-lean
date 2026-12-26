module

public import Hubbard.CleanChart

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {f g : D → ℂ} {A B : ℝ}
variable {S : Scope X D} {C : D → Prop} {W b σ θ : ℝ}
  {Y : Finset X} {p : D → X → ℝ}

theorem Limited.zero (Y : Finset X) (p : D → X → ℝ) (b x : ℝ) :
    Limited Y p b x 0 (fun _ => 0) :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp,by simp,by simp⟩

theorem Limited.scale (hf : Limited Y p b x A f) (z : ℂ) :
    Limited Y p b x (‖z‖*A) (fun t => z * f t) := by
  obtain ⟨J,F,v,c,hv,hc,rfl⟩ := hf
  refine ⟨J,F,v,fun i => z*c i,hv,?_,?_⟩
  · simp only [norm_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  simp only [mul_sum,mul_assoc]

theorem Wiener.relative (hf : Wiener (value (Y:=Y) (b:=b) p) (price σ) f A)
    (hs : 0 ≤ σ) (hx : 0 ≤ x) :
    ∃ g, Limited Y p b x A g ∧ ∀ t,
      ‖f t-g t‖ ≤ 2*A * Real.exp (-(σ * x^order)) := by
  have ha := hf.nonneg (law hs p)
  rcases ha.eq_or_lt with he|ha
  · subst A
    refine ⟨_,Limited.zero Y p b x,fun t => ?_⟩
    simpa using hf.bound (law hs p) t
  obtain ⟨u,h,he⟩ := hf.finite (show 0 < A / cost σ x by unfold cost;positivity)
  obtain ⟨g,hg,ht⟩ := h.truncate hs hx
  refine ⟨g,hg,fun t => ?_⟩
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (he t) (ht t))
  rwa [← add_div,← two_mul,div_eq_mul_inv,cost,← Real.exp_neg] at hh

def Scope.bounded (S : Scope X D) (W : ℝ) : Prop :=
  ∀ i j, S.near i j → ∀ θ t, |mix θ (S.wedge i j t)| ≤ W

inductive Focus (S : Scope X D) (θ x : ℝ) : (D → ℂ) → ℝ → Prop
  | zero : Focus S θ x (fun _ => 0) 0
  | pair {i j : X} {f : D → ℂ} {A : ℝ} :
      S.near i j → Limited S.Y (S.axis θ) S.b x A f →
      Focus S θ x (fun t => (mix θ (S.wedge i j t):ℂ) * f t) A
  | add {f g : D → ℂ} {A B : ℝ} :
      Focus S θ x f A → Focus S θ x g B → Focus S θ x (fun t => f t + g t) (A+B)
  | mono {f : D → ℂ} {A B : ℝ} : Focus S θ x f A → A ≤ B → Focus S θ x f B

theorem Focus.bound (h : Focus S θ x f A) (hw : S.bounded W) (hW : 0 ≤ W) (t : D) :
    ‖f t‖ ≤ W*A := by
  induction h with
  | zero => simp
  | pair hij hf =>
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hw _ _ hij _ _) (hf.bound t) (norm_nonneg _) hW
  | add _ _ ha hb =>
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  | mono _ h ih => exact ih.trans (mul_le_mul_of_nonneg_left h hW)

def tailError (σ x W A : ℝ) := 4*W*A*Real.exp (-(σ*x^order))

theorem Coeff.focus {i j : X} (h : Coeff S C f A) (hij : S.near i j)
    (hw : S.bounded W) (hW : 0 ≤ W) (hx : 0 ≤ x) :
    ∃ H : ℂ → D → ℂ, PositivePowers H ∧ H 0 = (fun t => S.wedge i j t * f t) ∧
      ∀ θ : ℝ, ∃ g, Focus S θ x g (2*A) ∧ ∀ t, C t →
        ‖H (turn θ) t - g t‖ ≤ tailError S.σ x W A := by
  obtain ⟨F,hF,rfl,h⟩ := h
  let V := S.wedge i j
  have hu := PositivePowers.affine V (fun t => conj (V t))
  refine ⟨_,hu.mul hF,by simp [V],fun θ => ?_⟩
  obtain ⟨v,hv,he⟩ := h θ
  obtain ⟨g,hg,hg'⟩ := Wiener.relative hv S.pos.le hx
  have hh : Limited S.Y (S.axis θ) S.b x (2*A) (fun t => (2*ray θ)*g t) := by
    simpa only [norm_mul,Complex.norm_two,norm_ray,mul_one] using hg.scale (2*ray θ)
  refine ⟨_,Focus.pair hij hh,fun t ht => ?_⟩
  change ‖(V t + turn θ * conj (V t))* F (turn θ) t - (mix θ (V t):ℂ)*(2*ray θ*g t)‖ ≤ _
  rw [rotate,← he t ht,mul_left_comm (mix θ (V t):ℂ) (2*ray θ),
    ← mul_assoc (2*ray θ),← mul_sub,norm_mul,norm_mul,norm_mul,
    Complex.norm_two,norm_ray,mul_one,norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hw i j hij θ t) (by norm_num : (0:ℝ) ≤ 2))
    (hg' t) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold tailError
  ring

end Hubbard.Trig

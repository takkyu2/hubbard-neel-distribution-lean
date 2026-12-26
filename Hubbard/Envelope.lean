module

public import Hubbard.SquareWeights

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {G D : Type} {χ : G → D → ℂ} {w : G → ℝ}
  {f g : D → ℂ} {A B : ℝ}

/-- A finite sum with a certified bound on weighted total variation. The labels
are allowed to repeat. No convergence theorem for Fourier series is required. -/
def Envelope (χ : G → D → ℂ) (w : G → ℝ) (f : D → ℂ) (A : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (v : J → G) (c : J → ℂ),
    (∑ i, ‖c i‖ * w (v i)) ≤ A ∧ f = fun t => ∑ i, c i * χ (v i) t

structure Law [AddMonoid G] (χ : G → D → ℂ) (w : G → ℝ) : Prop where
  first : ∀ t, χ 0 t = 1
  compose : ∀ a b t, χ (a+b) t = χ a t * χ b t
  unit : ∀ k t, ‖χ k t‖ = 1
  start : w 0 = 1
  lower : ∀ k, 1 ≤ w k
  step : ∀ i j, w (i+j) ≤ w i * w j

theorem Envelope.mono (h : Envelope χ w f A) (h' : A ≤ B) : Envelope χ w f B := by
  obtain ⟨J,F,v,c,hc,rfl⟩ := h
  exact ⟨J,F,v,c,hc.trans h',rfl⟩

theorem Envelope.of_sum {J : Type} (s : Finset J) (v : J → G) (c : J → ℂ)
    (h : (∑ i ∈ s, ‖c i‖ * w (v i)) ≤ A) :
    Envelope χ w (fun t => ∑ i ∈ s, c i * χ (v i) t) A :=
  ⟨s,inferInstance,fun i => v i.val,fun i => c i.val,
    (sum_attach s (fun i => ‖c i‖ * w (v i))).trans_le h,
    funext fun t => (sum_attach s (fun i => c i * χ (v i) t)).symm⟩

theorem Envelope.add (hf : Envelope χ w f A) (hg : Envelope χ w g B) :
    Envelope χ w (fun t => f t + g t) (A+B) := by
  obtain ⟨J,F,v,c,hc,rfl⟩ := hf
  obtain ⟨K,H,u,d,hd,rfl⟩ := hg
  refine ⟨J ⊕ K,inferInstance,Sum.elim v u,Sum.elim c d,?_,?_⟩
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact add_le_add hc hd
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem Envelope.scale (h : Envelope χ w f A) (z : ℂ) :
    Envelope χ w (fun t => z * f t) (‖z‖*A) := by
  obtain ⟨J,F,v,c,hc,rfl⟩ := h
  refine ⟨J,F,v,fun i => z * c i,?_,?_⟩
  · simp only [norm_mul,mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  · simp only [mul_sum,mul_assoc]

theorem Envelope.sub (hf : Envelope χ w f A) (hg : Envelope χ w g B) :
    Envelope χ w (fun t => f t - g t) (A+B) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Envelope.sum {J : Type} (s : Finset J) {f : J → D → ℂ} {A : J → ℝ}
    (h : ∀ i ∈ s, Envelope χ w (f i) (A i)) :
    Envelope χ w (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, A i) := by
  choose J' F' v c hc he using fun i : s => h i.val i.property
  let _ := F'
  refine ⟨Σ i, J' i,inferInstance,fun i => v i.1 i.2,fun i => c i.1 i.2,?_,?_⟩
  · rw [Fintype.sum_sigma]
    exact (sum_le_sum (fun i _ => hc i)).trans_eq (sum_attach s A)
  · funext t
    rw [Fintype.sum_sigma,← sum_attach s (fun i => f i t)]
    exact sum_congr rfl fun i _ => congrFun (he i) t

variable [AddMonoid G]

theorem Envelope.nonneg (hf : Envelope χ w f A) (h : Law χ w) : 0 ≤ A := by
  obtain ⟨J,F,v,c,hc,_⟩ := hf
  exact le_trans (sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
    (zero_le_one.trans (h.lower _))) hc

theorem Envelope.bound (hf : Envelope χ w f A) (h : Law χ w) (t : D) : ‖f t‖ ≤ A := by
  obtain ⟨J,F,v,c,hc,rfl⟩ := hf
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum fun i _ => ?_) hc)
  rw [norm_mul,h.unit]
  exact mul_le_mul_of_nonneg_left (h.lower _) (norm_nonneg _)

theorem Law.const (h : Law χ w) (z : ℂ) : Envelope χ w (fun _ => z) ‖z‖ := by
  exact ⟨Unit,inferInstance,fun _ => 0,fun _ => z,by simp [h.start],by simp [h.first]⟩

theorem Envelope.mul (hf : Envelope χ w f A) (hg : Envelope χ w g B) (h : Law χ w) :
    Envelope χ w (fun t => f t * g t) (A*B) := by
  have ha := hf.nonneg h
  obtain ⟨J,F,v,c,hc,rfl⟩ := hf
  obtain ⟨K,H,u,d,hd,rfl⟩ := hg
  refine ⟨J × K,inferInstance,fun i => v i.1 + u i.2,fun i => c i.1 * d i.2,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    refine le_trans ?_ (mul_le_mul hc hd (sum_nonneg (fun j _ =>
      mul_nonneg (norm_nonneg _) (zero_le_one.trans (h.lower _)))) ha)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [norm_mul,mul_mul_mul_comm ‖c i‖ (w (v i))]
    exact mul_le_mul_of_nonneg_left (h.step _ _) (by positivity)
  · funext t
    rw [Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [h.compose]
    ring

theorem Envelope.pow (hf : Envelope χ w f A) (h : Law χ w) (n : ℕ) :
    Envelope χ w (fun t => f t ^ n) (A^n) := by
  induction n with
  | zero => simpa using h.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf h

theorem Envelope.prod {J : Type} (s : Finset J) {f : J → D → ℂ} {A : J → ℝ}
    (hf : ∀ i ∈ s, Envelope χ w (f i) (A i)) (h : Law χ w) :
    Envelope χ w (fun t => ∏ i ∈ s, f i t) (∏ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj)) h

end Hubbard.Trig

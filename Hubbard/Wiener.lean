module

public import Hubbard.ExtendLine

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {G D : Type} {χ : G → D → ℂ} {w : G → ℝ}
  {f g : D → ℂ} {A B : ℝ}
variable {F H : ℕ → D → ℂ}

/-- Uniform closure with a fixed bound on the weighted coefficient sum. -/
def Wiener (χ : G → D → ℂ) (w : G → ℝ) (f : D → ℂ) (A : ℝ) : Prop :=
  ∃ F : ℕ → D → ℂ, TendstoUniformly F f atTop ∧ ∀ n, Envelope χ w (F n) A

theorem uniform_constant (f : D → ℂ) :
    TendstoUniformly (fun _ : ℕ => f) f atTop :=
  Metric.tendstoUniformly_iff.mpr fun _ h => Eventually.of_forall fun _ _ => by simpa

theorem uniform_bound (h : TendstoUniformly F f atTop)
    (hf : ∀ n t, ‖F n t‖ ≤ A) (t : D) : ‖f t‖ ≤ A :=
  le_of_tendsto' (h.tendsto_at t).norm fun n => hf n t

theorem uniform_mul (hf : TendstoUniformly F f atTop) (hg : TendstoUniformly H g atTop)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : ∀ n t, ‖F n t‖ ≤ A) (hv : ∀ n t, ‖H n t‖ ≤ B) :
    TendstoUniformly (fun n t => F n t * H n t) (fun t => f t * g t) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  let η := ε/(A+B+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hf η hη,
    Metric.tendstoUniformly_iff.mp hg η hη] with n hn hm t
  have hf' := hn t
  have hg' := hm t
  rw [dist_eq_norm] at hf' hg' ⊢
  rw [show f t * g t - F n t * H n t =
    f t * (g t - H n t) + (f t - F n t) * H n t by ring]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,norm_mul]
  refine lt_of_le_of_lt (add_le_add
    (mul_le_mul (uniform_bound hf hu t) hg'.le (norm_nonneg _) hA)
    (mul_le_mul hf'.le (hv n t) (norm_nonneg _) hη.le)) ?_
  have heq : η*(A+B+1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

theorem uniform_pow (hf : TendstoUniformly F f atTop) (hA : 0 ≤ A)
    (hu : ∀ n t, ‖F n t‖ ≤ A) (j : ℕ) :
    TendstoUniformly (fun n t => F n t ^ j) (fun t => f t ^ j) atTop := by
  induction j with
  | zero => simpa only [pow_zero] using uniform_constant (fun _ : D => (1:ℂ))
  | succ j ih =>
    simp only [pow_succ]
    exact uniform_mul ih hf (pow_nonneg hA j) hA (fun n t => by
      rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hu n t) _) hu

theorem Envelope.wiener (hf : Envelope χ w f A) : Wiener χ w f A :=
  ⟨fun _ => f,uniform_constant f,fun _ => hf⟩

theorem Wiener.mono (hf : Wiener χ w f A) (h : A ≤ B) : Wiener χ w f B := by
  obtain ⟨F,hl,hF⟩ := hf
  exact ⟨F,hl,fun n => (hF n).mono h⟩

theorem Wiener.add (hf : Wiener χ w f A) (hg : Wiener χ w g B) :
    Wiener χ w (fun t => f t + g t) (A+B) := by
  obtain ⟨F,hl,hF⟩ := hf
  obtain ⟨H,hm,hH⟩ := hg
  exact ⟨F+H,hl.add hm,fun n => (hF n).add (hH n)⟩

theorem Wiener.sub (hf : Wiener χ w f A) (hg : Wiener χ w g B) :
    Wiener χ w (fun t => f t - g t) (A+B) := by
  obtain ⟨F,hl,hF⟩ := hf
  obtain ⟨H,hm,hH⟩ := hg
  exact ⟨F-H,hl.sub hm,fun n => (hF n).sub (hH n)⟩

variable [AddMonoid G]

theorem Wiener.nonneg (hf : Wiener χ w f A) (h : Law χ w) : 0 ≤ A := by
  obtain ⟨F,hl,hF⟩ := hf
  exact (hF 0).nonneg h

theorem Wiener.bound (hf : Wiener χ w f A) (h : Law χ w) (t : D) : ‖f t‖ ≤ A := by
  obtain ⟨F,hl,hF⟩ := hf
  exact uniform_bound hl (fun n => (hF n).bound h) t

theorem Wiener.mul (hf : Wiener χ w f A) (hg : Wiener χ w g B) (h : Law χ w) :
    Wiener χ w (fun t => f t * g t) (A*B) := by
  obtain ⟨F,hl,hF⟩ := hf
  obtain ⟨H,hm,hH⟩ := hg
  exact ⟨_,uniform_mul hl hm ((hF 0).nonneg h) ((hH 0).nonneg h)
    (fun n => (hF n).bound h) (fun n => (hH n).bound h),
    fun n => (hF n).mul (hH n) h⟩

theorem Wiener.pow (hf : Wiener χ w f A) (h : Law χ w) (j : ℕ) :
    Wiener χ w (fun t => f t ^ j) (A^j) := by
  obtain ⟨F,hl,hF⟩ := hf
  exact ⟨_,uniform_pow hl ((hF 0).nonneg h) (fun n => (hF n).bound h) j,
    fun n => (hF n).pow h j⟩

theorem Wiener.sum {J : Type} (s : Finset J) {f : J → D → ℂ} {A : J → ℝ}
    (hf : ∀ i ∈ s, Wiener χ w (f i) (A i)) (h : Law χ w) :
    Wiener χ w (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (h.const 0).wiener
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Wiener.prod {J : Type} (s : Finset J) {f : J → D → ℂ} {A : J → ℝ}
    (hf : ∀ i ∈ s, Wiener χ w (f i) (A i)) (h : Law χ w) :
    Wiener χ w (fun t => ∏ i ∈ s, f i t) (∏ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (h.const 1).wiener
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj)) h

end Hubbard.Trig

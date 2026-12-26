module

public import Hubbard.Wiener

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {G D : Type} {χ : G → D → ℂ} {w : G → ℝ}
  {f g : D → ℂ} {A B : ℝ}
variable {F H : ℕ → D → ℂ}
variable {ε σ ρ δ m : ℝ} {z w' : ℂ} {u : D → ℝ}

/-- A signal whose integer frequencies embed in the destination weighting. -/
def Carrier (χ : G → D → ℂ) (w : G → ℝ) (σ : ℝ) (u : D → ℝ) : Prop :=
  ∃ φ : ℤ → G, (∀ k t, χ (φ k) t = wave k (u t)) ∧ ∀ k, w (φ k) ≤ tariff σ k

theorem Carrier.lift (hc : Carrier χ w σ u) {f : ℝ → ℂ}
    (hf : Envelope wave (tariff σ) f A) : Envelope χ w (fun t => f (u t)) A := by
  obtain ⟨φ,he,hw⟩ := hc
  obtain ⟨J,F,v,c,h,rfl⟩ := hf
  exact ⟨J,F,φ ∘ v,c,(sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hw (v i)) (norm_nonneg _)).trans h,
    by simp only [Function.comp_apply,he]⟩

theorem Carrier.increase (hc : Carrier χ w σ u) (h : σ ≤ ε) : Carrier χ w ε u := by
  obtain ⟨φ,he,hw⟩ := hc
  exact ⟨φ,he,fun k => (hw k).trans
    (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem Carrier.pull (hc : Carrier χ w σ u) {f : ℝ → ℂ}
    (hf : Wiener wave (tariff σ) f A) : Wiener χ w (fun t => f (u t)) A := by
  obtain ⟨F,hl,hF⟩ := hf
  exact ⟨_,hl.comp u,fun n => hc.lift (hF n)⟩

theorem Wiener.finite (hf : Wiener χ w f A) {η : ℝ} (hη : 0 < η) :
    ∃ g, Envelope χ w g A ∧ ∀ t, ‖f t - g t‖ ≤ η := by
  obtain ⟨F,hl,hF⟩ := hf
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformly_iff.mp hl η hη).exists
  exact ⟨F n,hF n,fun t => by simpa only [dist_eq_norm] using (hn t).le⟩

theorem Extended.pull {u : D → ℝ}
    (hu : Carrier χ w ε u) {f : ℝ → ℂ} {M : ℝ}
    (hf : Extended m M δ ε z w' f) :
    Wiener χ w (fun t => f (u t)) (total ε * M) := by
  obtain ⟨F,hl,hF⟩ := hf.2
  exact hu.pull ⟨F,hl,fun n => (hF n).1⟩

/-- Two exact extensions of the same affine signal. At points in the smaller
interior the two functions coincide. Only the first one is contracting. -/
structure Rates (m M δ ε σ ρ : ℝ) : Prop where
  pos : 0 < ε
  weak : 0 < σ
  shrink : σ ≤ ε
  speed : 0 < ρ
  slow : ρ < 1
  inside : 0 < m
  outer : m < M
  extend : Approximates δ ε
  powers : ∀ {f : ℝ → ℂ}, Envelope wave (tariff ε) f (total ε * M) →
    (∀ t, ‖f t‖ ≤ M) → ∀ n : ℕ,
      Envelope wave (tariff σ) (fun t => f t ^ n) (total σ * ρ^n)

theorem rates (hd : 0 < δ) (hd' : δ ≤ 1/2) (hm : 0 < m) (hM : m < M) (hM' : M < 1) :
    ∃ ε σ ρ : ℝ, Rates m M δ ε σ ρ := by
  obtain ⟨ε,he,hh⟩ := approximation hd hd'
  have ht := zero_lt_one.trans_le (total_ge he)
  obtain ⟨σ,ρ,hs,hs',hr,hr',h⟩ := spectral he (hm.trans hM) hM'
    (mul_pos ht (hm.trans hM))
  exact ⟨ε,σ,ρ,he,hs,hs',hr,hr',hm,hM,hh,h⟩

theorem Rates.safe (h : Rates m M δ ε σ ρ) (z w' : ℂ) (hu : Carrier χ w σ u) :
    ∃ f : D → ℂ, (∀ t, Interior m δ z w' (u t) → f t = z+(u t:ℂ)*w') ∧
      ∀ j : ℕ, Wiener χ w (fun t => f t ^ j) (total σ * ρ^j) := by
  obtain ⟨f,hf,F,hl,hF⟩ := Approximates.extend h.extend h.pos h.inside h.outer z w'
  refine ⟨fun t => f (u t),fun t => hf _,fun j => hu.pull (f:=fun a => f a ^ j) ?_⟩
  exact ⟨_,uniform_pow hl (h.inside.trans h.outer).le (fun n => (hF n).2) j,
    fun n => h.powers (hF n).1 (hF n).2 j⟩

theorem Rates.free (h : Rates m M δ ε σ ρ) (z w' : ℂ) (hu : Carrier χ w σ u)
    (hA : 0 < A) (hB : A < B) :
    ∃ f : D → ℂ, (∀ t, Interior A δ z w' (u t) → f t = z+(u t:ℂ)*w') ∧
      Wiener χ w f (total ε * B) := by
  obtain ⟨f,hf⟩ := Approximates.extend h.extend h.pos hA hB z w'
  exact ⟨fun t => f (u t),fun t => hf.1 _,hf.pull (hu.increase h.shrink)⟩

end Hubbard.Trig

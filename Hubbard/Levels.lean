module

public import Hubbard.Circuit

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace

namespace Hubbard.Circuit
open Motion

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {Q K : ℝ}
    {𝒮 : Set (E →L[ℂ] E)} {φ : E →L[ℂ] F} {X : E}


variable {U : ℕ → E → Prop} {D : ℝ}

/-- Estimate for a single action as tested by all linear observations
bounded on the next level. The levels need not be linear subspaces. -/
def Step (U : ℕ → E → Prop) (A : E →L[ℂ] E) (K : ℝ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (n : ℕ)
    (X : E), U n X → ∀ (ψ : E →L[ℂ] F) (c : ℝ), 0 ≤ c →
    (∀ Y, U (n+1) Y → ‖ψ Y‖ ≤ c * ‖Y‖) → ‖ψ (A X)‖ ≤ c * (K*(n+1)) * ‖X‖

def Detection (U : ℕ → E → Prop) (φ : E →L[ℂ] F) (Q D : ℝ) : Prop :=
  ∀ n X, U n X → ‖φ X‖ ≤ Q*D^n*‖X‖

variable {A B : E →L[ℂ] E}
theorem Step.mono (h : Step U A K) {L : ℝ} (hk : K ≤ L) : Step U A L := by
  intro F _ _ n X hx ψ c hc hy
  exact (h n X hx ψ c hc hy).trans (by gcongr)

theorem Step.add (h : Step U A K) (g : Step U B Q) : Step U (A+B) (K+Q) := by
  intro F _ _ n X hx ψ c hc hy
  rw [add_apply,map_add]
  exact (norm_add_le ..).trans ((add_le_add (h n X hx ψ c hc hy)
    (g n X hx ψ c hc hy)).trans_eq (by ring))

theorem Step.neg (h : Step U A K) : Step U (-A) K := by
  intro F _ _ n X hx ψ c hc hy
  rw [neg_apply,map_neg,norm_neg]
  exact h n X hx ψ c hc hy

theorem Detection.word (h : Detection U φ Q D) (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (g : ∀ A ∈ 𝒮, Step U A K) (hk : 0 ≤ K)
    (W) (hw : Admissible 𝒮 W) (n : ℕ) (X : E) (hx : U n X) :
    ‖φ (W.prod X)‖ * n.factorial ≤
      Q*D^(n+W.length)*K^W.length*(n+W.length).factorial*‖X‖ := by
  induction W using List.reverseRecOn generalizing n X with
  | nil =>
    simp only [List.prod_nil,one_apply_eq_self,List.length_nil,add_zero,pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_right (h n X hx) (by positivity : 0 ≤ (n.factorial:ℝ))).trans_eq
      (by ring)
  | append_singleton W A ih =>
    have hl : Admissible 𝒮 W := fun i hi => hw _ (List.mem_append_left _ hi)
    let c := Q*D^(n+1+W.length)*K^W.length*(n+1+W.length).factorial/↑(n+1).factorial
    have hc : 0 ≤ c := by unfold c; positivity
    have hh := g A (hw _ (by simp)) n X hx (φ.comp W.prod) c hc (by
      intro Y hy
      change ‖φ (W.prod Y)‖ ≤ c * ‖Y‖
      unfold c
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity)).mpr (ih hl (n+1) Y hy))
    rw [List.prod_append,List.prod_singleton,mul_apply_eq_comp,List.length_append,
      List.length_singleton]
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (n.factorial:ℝ))).trans_eq ?_
    unfold c
    rw [Nat.factorial_succ n,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      show n+1+W.length = n+(W.length+1) by omega,pow_succ K]
    have hf : 0 < (n.factorial:ℝ) := by positivity
    field_simp

theorem Detection.growth (h : Detection U φ Q D) (hq : 0 ≤ Q) (hd : 0 ≤ D)
    (g : ∀ A ∈ 𝒮, Step U A K) (hk : 0 ≤ K) (hx : U 0 X) :
    Growth 𝒮 φ X (Q*‖X‖) (D*K) := by
  intro W hw
  have hh := h.word hq hd g hk W hw 0 X hx
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,zero_add] at hh
  exact hh.trans_eq (by rw [mul_pow]; ring)

end Hubbard.Circuit

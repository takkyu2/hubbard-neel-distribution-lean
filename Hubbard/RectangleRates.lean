module

public import Hubbard.LogRate

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {A B C E : Channel M} {H K : Operator M}

open NormedSpace
variable {p q t : ℝ} {R S V : Operator M} {o}

theorem HiRate.linear (hp : HiRate H p) (h : Approx o H) :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t → logZ H t ≤ c + t*p := by
  obtain ⟨a,ha,hb⟩ := hp
  let b := mass (ket (1 : Op M)) + 1
  have hb0 : 0 < b := add_pos_of_nonneg_of_pos (mass_nonneg _) one_pos
  refine ⟨Real.log (a*b),fun t ht => ?_⟩
  have hv : board H t ≤ ‖Flow.U H t‖ * b :=
    (Complex.re_le_norm _).trans ((Bound.expectation _ _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  have hu : board H t ≤ a*b*Real.exp (t*p) := by
    rw [mul_right_comm]
    exact hv.trans (mul_le_mul_of_nonneg_right (hb t ht) hb0.le)
  have hl := Real.log_le_log (zero_lt_one.trans_le (h.lower ht)) hu
  rwa [Real.log_mul (mul_pos ha hb0).ne' (Real.exp_pos _).ne',Real.log_exp] at hl

theorem LoRate.linear (hp : LoRate H p) (h : Approx o H) :
    ∃ c : ℝ, ∀ t : ℝ, 0 < t → c + t*p ≤ logZ H t := by
  obtain ⟨a,ha,hb⟩ := hp
  obtain ⟨b,hb0,hc⟩ := h.bounds
  refine ⟨-Real.log (a*b),fun t ht => ?_⟩
  have hu : Real.exp (t*p) ≤ a*b*board H t := by
    rw [mul_assoc]
    exact (hb t ht).trans (mul_le_mul_of_nonneg_left (hc t ht) ha.le)
  have hl := Real.log_le_log (Real.exp_pos _) hu
  rw [Real.log_exp,Real.log_mul (by positivity) (zero_lt_one.trans_le (h.lower ht)).ne'] at hl
  unfold logZ
  linarith

def Rates (H : Operator M) (p : ℝ) := LoRate H p ∧ HiRate H p

theorem slopes {a b : ℝ} (h : ∀ t : ℝ, 0 < t → a + t*p ≤ b + t*q) : p ≤ q := by
  by_contra! hn
  have hp : 0 < p-q := sub_pos.mpr hn
  have hx := h ((|b-a|+1)/(p-q)) (by positivity)
  have he := div_mul_cancel₀ (|b-a|+1) hp.ne'
  linarith only [hx,he,le_abs_self (b-a)]

theorem approx_rectangle (h : Approx o H) {f g : M → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Approx o (rectangle o H f g a b c d) :=
  (h.add (incr_drive o hf ha le_rfl hb le_rfl).start).add
    (incr_drive o hg hc le_rfl hd le_rfl).start

theorem rectangle_rates (h : Approx o H) {f g : M → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {p₀₀ p₀₁ p₁₀ p₁₁ μ D : ℝ}
    (h₀₀ : Rates (rectangle o H f g a a a a) p₀₀)
    (h₀₁ : Rates (rectangle o H f g a a b b) p₀₁)
    (h₁₀ : Rates (rectangle o H f g b b a a) p₁₀)
    (h₁₁ : Rates (rectangle o H f g b b b b) p₁₁)
    (l : LoRate (rectangle o H f g a b a b) μ)
    (r : LoRate (rectangle o H f g b a b a) μ)
    (u : HiRate (rectangle o H f g b a a b) (μ+D))
    (v : HiRate (rectangle o H f g a b b a) (μ+D)) :
    |p₁₁ - p₁₀ - p₀₁ + p₀₀| ≤ 4*D := by
  have hb := ha.trans hab
  obtain ⟨L,hl⟩ := l.linear (approx_rectangle h hf hg ha hb ha hb)
  obtain ⟨R,hr⟩ := r.linear (approx_rectangle h hf hg hb ha hb ha)
  obtain ⟨U,hu⟩ := u.linear (approx_rectangle h hf hg hb ha ha hb)
  obtain ⟨V,hv⟩ := v.linear (approx_rectangle h hf hg ha hb hb ha)
  let C := 2*(U+V-L-R)
  have ht (t : ℝ) (ht : 0 < t) :
      |logZ (rectangle o H f g b b b b) t - logZ (rectangle o H f g b b a a) t -
        logZ (rectangle o H f g a a b b) t + logZ (rectangle o H f g a a a a) t| ≤ C + t*(4*D) := by
    apply (mixed_rectangle h hf hg ha hab ht).trans
    unfold C
    linarith only [hl t ht,hr t ht,hu t ht,hv t ht]
  rw [abs_le,neg_le]
  constructor
  · obtain ⟨A,hA⟩ := h₀₀.2.linear (approx_rectangle h hf hg ha ha ha ha)
    obtain ⟨B,hB⟩ := h₀₁.1.linear (approx_rectangle h hf hg ha ha hb hb)
    obtain ⟨E,hE⟩ := h₁₀.1.linear (approx_rectangle h hf hg hb hb ha ha)
    obtain ⟨F,hF⟩ := h₁₁.2.linear (approx_rectangle h hf hg hb hb hb hb)
    apply slopes (a := B+E-A-F) (b := C)
    intro t h₀
    linarith only [(abs_le.mp (ht t h₀)).1,hA t h₀,hB t h₀,hE t h₀,hF t h₀]
  · obtain ⟨A,hA⟩ := h₀₀.1.linear (approx_rectangle h hf hg ha ha ha ha)
    obtain ⟨B,hB⟩ := h₀₁.2.linear (approx_rectangle h hf hg ha ha hb hb)
    obtain ⟨E,hE⟩ := h₁₀.2.linear (approx_rectangle h hf hg hb hb ha ha)
    obtain ⟨F,hF⟩ := h₁₁.1.linear (approx_rectangle h hf hg hb hb hb hb)
    apply slopes (a := A+F-B-E) (b := C)
    intro t h₀
    linarith only [(abs_le.mp (ht t h₀)).2,hA t h₀,hB t h₀,hE t h₀,hF t h₀]

end Transverse
end Hubbard

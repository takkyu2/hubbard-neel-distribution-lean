module

public import Hubbard.CosineFilters

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {a δ : ℝ} {U : Finset ℕ} {s : Finset ℤ} {j : ℕ}
variable {c : ℤ → ℂ} {t : ℝ} {z w : ℂ}

def synth (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) :=
  ∑ k ∈ s, c k * wave k t

def blur (s : Finset ℤ) (c : ℤ → ℂ) (a : ℝ) (U : Finset ℕ) (t : ℝ) :=
  ∑ k ∈ s, (c k * damp a U k) * wave k t

theorem wave_avg (k : ℤ) (t x : ℝ) :
    (wave k (t+x) + wave k (t+ -x)) / 2 = (Real.cos ((k:ℝ)*x):ℂ) * wave k t := by
  rw [wave_shift,wave_shift,ofReal_cos,Complex.cos]
  unfold wave
  push_cast
  simp only [neg_mul,mul_neg,mul_assoc]
  ring

theorem blur_insert (hj : j ∉ U) :
    blur s c a (insert j U) t =
    (blur s c a U (t+step a j) + blur s c a U (t+ -step a j)) / 2 := by
  rw [blur,blur,blur,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro k _
  rw [← mul_add,mul_div_assoc,wave_avg]
  simp only [damp,prod_insert hj]
  ring

theorem norm_avg {u v z x : ℂ} (hu : ‖u-(x+z)‖ ≤ M) (hv : ‖v-(x-z)‖ ≤ M) :
    ‖(u+v)/2 - (x:ℂ)‖ ≤ M := by
  rw [show (u+v)/2 - (x:ℂ) = ((u-(x+z))+(v-(x-z)))/2 by ring,
    norm_div,Complex.norm_two,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (norm_add_le _ _).trans (by linarith)

theorem blur_near (ha : 0 ≤ a)
    (h : ∀ y : ℝ, |y| ≤ ∑ j ∈ U, step a j →
      ‖synth s c (t+y) - (z + (y:ℂ)*w)‖ ≤ M) :
    ‖blur s c a U t - z‖ ≤ M := by
  induction U using Finset.induction_on generalizing t z with
  | empty => simpa [blur,damp,synth] using h 0 (by simp)
  | @insert j U hj ih =>
    rw [blur_insert hj]
    simp only [sum_insert hj] at h
    have hs (x : ℝ) (hx : |x| ≤ step a j) :
        ‖blur s c a U (t+x) - (z + (x:ℂ)*w)‖ ≤ M := by
      apply ih
      intro y hy
      have hh := h (x+y) ((abs_add_le _ _).trans (add_le_add hx hy))
      simpa only [add_assoc,ofReal_add,add_mul] using hh
    apply norm_avg (z:=(step a j:ℂ)*w)
    · exact hs _ (abs_of_nonneg (step_nn ha j)).le
    · simpa only [ofReal_neg,neg_mul,sub_eq_add_neg] using
        hs (-step a j) (by rw [abs_neg,abs_of_nonneg (step_nn ha j)])

theorem blur_bound (ha : 0 ≤ a) (h : ∀ t : ℝ, ‖synth s c t‖ ≤ M) (t : ℝ) :
    ‖blur s c a U t‖ ≤ M := by
  rw [← sub_zero (blur s c a U t)]
  apply blur_near (w:=0) ha
  intro y _
  simpa using h (t+y)

theorem blur_cost {ε : ℝ} (he : 0 < ε) (hm : 0 ≤ M)
    (h : ∀ t : ℝ, ‖synth s c t‖ ≤ M)
    (hu : ∀ k ∈ s, ‖damp a U k‖ * tariff (2*ε) k ≤ 1) :
    Envelope wave (tariff ε) (blur s c a U) (total ε * M) := by
  apply of_decay he hm
  intro k hk
  rw [norm_mul,mul_assoc]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hu k hk)).trans (coeff_bound hk h)

theorem smooth_sum (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Finset ℤ) (c : ℤ → ℂ) {M : ℝ}, 0 ≤ M →
      (∀ t : ℝ, ‖synth s c t‖ ≤ M) →
      ∃ f, Envelope wave (tariff ε) f (total ε * M) ∧ (∀ t, ‖f t‖ ≤ M) ∧
        ∀ {t : ℝ} {z w : ℂ} {η : ℝ}, (∀ y : ℝ, |y| ≤ δ →
          ‖synth s c (t+y) - (z + (y:ℂ)*w)‖ ≤ η) → ‖f t - z‖ ≤ η := by
  obtain ⟨ε,a,he,ha,hU⟩ := damp_all hd
  refine ⟨ε,he,?_⟩
  intro s c M hM h
  obtain ⟨U,hw,hu⟩ := hU s
  exact ⟨blur s c a U,blur_cost he hM h hu,blur_bound ha.le h,
    fun hp => blur_near ha.le (fun y hy => hp y (hy.trans hw))⟩

end Hubbard.Trig

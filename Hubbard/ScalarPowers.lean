module

public import Hubbard.FrequencyCost

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {σ τ ε ρ A B : ℝ} {f : ℝ → ℂ}

/-- Interpolate a uniform bound and a bound with a positive exponential weight. -/
theorem geometric_bound (hy : 0 ≤ y) (hx : y ≤ x) (hb : y * B ≤ A)
    (hB : 0 ≤ B) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    y * B^τ ≤ x^(1-τ)*A^τ := by
  refine le_trans ?_ (mul_le_mul (Real.rpow_le_rpow hy hx (sub_nonneg.mpr ht'))
    (Real.rpow_le_rpow (mul_nonneg hy hB) hb ht) (by positivity)
    (Real.rpow_nonneg (hy.trans hx) _))
  rw [Real.mul_rpow hy hB,← mul_assoc,← Real.rpow_add_of_nonneg hy (sub_nonneg.mpr ht') ht,
    sub_add_cancel,Real.rpow_one]

theorem interp_choice (hρ : 0 < ρ) (hρ' : ρ < 1) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ρ^(1-τ)*A^τ < 1 := by
  have hc : Continuous (fun t : ℝ => ρ^(1-t)*A^t) :=
    ((Real.continuous_const_rpow hρ.ne').comp (continuous_const.sub continuous_id)).mul
      (Real.continuous_const_rpow hA.ne')
  have hv := (hc.continuousAt (x:=0)).eventually (gt_mem_nhds
    (show ρ^(1-(0:ℝ))*A^(0:ℝ) < 1 by simpa))
  exact ((eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1))).and
    (eventually_nhdsWithin_of_eventually_nhds hv))) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 ∧ t ≤ 1 ∧ ρ^(1-t)*A^t < 1).exists

theorem pow_split (hx : 0 ≤ x) (n : ℕ) (τ : ℝ) : (x^n)^τ = (x^τ)^n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

theorem tariff_rpow (ε τ : ℝ) (k : ℤ) :
    tariff ε k ^ τ = tariff (ε*τ) k := by
  unfold tariff cost
  rw [← Real.exp_mul,mul_right_comm]

theorem of_decay {s : Finset ℤ} {c : ℤ → ℂ} (hε : 0 < ε) (hA : 0 ≤ A)
    (h : ∀ k ∈ s, ‖c k‖ * tariff (2*ε) k ≤ A) :
    Envelope wave (tariff ε) (fun t => ∑ j ∈ s, c j * wave j t) (total ε * A) := by
  apply Envelope.of_sum s id c
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_cost_le hε s) hA)
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  have ht := h k hk
  rw [two_mul,tariff_add,← mul_assoc] at ht
  rw [mul_comm (tariff ε k)⁻¹,← div_eq_mul_inv]
  exact (le_div_iff₀ (zero_lt_one.trans_le ((wave_law hε.le).lower _))).mpr ht

theorem interpolate (he : 0 < ε) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hx : 0 ≤ x) (hA : 0 ≤ A)
    (hf : Envelope wave (tariff ε) f A) (hm : ∀ t, ‖f t‖ ≤ x) :
    Envelope wave (tariff (ε*τ/2)) f (total (ε*τ/2)*(x^(1-τ)*A^τ)) := by
  obtain ⟨s,c,rfl,hc⟩ := hf.collapse (wave_law he.le)
  apply of_decay (by positivity) (by positivity)
  intro k hk
  have hh := geometric_bound (norm_nonneg _) (coeff_bound hk hm) (hc k hk)
    (zero_le_one.trans ((wave_law he.le).lower k)) ht.le ht'
  rw [show 2 * (ε*τ/2) = ε*τ by ring,← tariff_rpow]
  exact hh

/-- A scalar contraction remains exponentially contracting in a weaker
weighted Fourier norm. The new constants are uniform in the polynomial. -/
theorem spectral (he : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ < 1) (hA : 0 < A) :
    ∃ σ B : ℝ, 0 < σ ∧ σ ≤ ε ∧ 0 < B ∧ B < 1 ∧
      ∀ {f : ℝ → ℂ}, Envelope wave (tariff ε) f A → (∀ t, ‖f t‖ ≤ ρ) →
        ∀ n : ℕ, Envelope wave (tariff σ) (fun t => f t ^ n) (total σ * B^n) := by
  obtain ⟨τ,ht,ht',hb⟩ := interp_choice hρ hρ' hA
  refine ⟨ε*τ/2,ρ^(1-τ)*A^τ,by positivity,by nlinarith,by positivity,hb,?_⟩
  intro f hf hm n
  have hh := interpolate he ht ht' (pow_nonneg hρ.le n) (pow_nonneg hA.le n)
    (hf.pow (wave_law he.le) n) (fun t => by rw [norm_pow];gcongr;exact hm t)
  rw [mul_pow]
  rwa [pow_split hρ.le n,pow_split hA.le n] at hh

end Hubbard.Trig

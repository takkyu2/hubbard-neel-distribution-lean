module

public import Hubbard.Motion

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Barrier

variable {S : Type} [Fintype S] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → S → E} {w : S → ℝ}

theorem fence (h0 : ∀ s, ‖f 0 s‖ ≤ 1)
    (hd : ∀ t s, HasDerivAt (fun a => f a s) (g t s) t)
    (hb : ∀ (K : ℝ), 0 ≤ K → ∀ t ∈ Icc (0:ℝ) 1,
      (∀ s, ‖f t s‖ ≤ K*Real.exp (w s*t)) → ∀ s, ‖g t s‖ ≤ K*Real.exp (w s*t)*w s) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ s, ‖f t s‖ ≤ Real.exp (w s*t) := by
  intro t ht s
  let H (x : ℝ) (i : S) := ‖f x i‖ / Real.exp (w i*x)
  have hc (i) : Continuous (fun x => f x i) := continuous_iff_continuousAt.mpr
    fun x => (hd x i).continuousAt
  have hm (i) : ∃ x ∈ Icc (0:ℝ) 1, IsMaxOn (fun a => H a i) (Icc (0:ℝ) 1) x :=
    isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ (((hc i).norm.div
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)) fun x =>
      (Real.exp_pos _).ne').continuousOn)
  choose y hy hmax using hm
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => H (y i) i)
    (Finset.univ_nonempty_iff.mpr ⟨s⟩)
  let K := H (y j) j
  have hk : 0 ≤ K := by unfold K H; positivity
  have hu (a) (ha : a ∈ Icc (0:ℝ) 1) (i) : ‖f a i‖ ≤ K*Real.exp (w i*a) :=
    (div_le_iff₀ (Real.exp_pos _)).mp ((hmax i ha).trans (hj i (Finset.mem_univ _)))
  let B (a : ℝ) := K*Real.exp (w j*a)+(1-K)
  have hB (a : ℝ) : HasDerivAt B (K*Real.exp (w j*a)*w j) a := by
    simpa only [B,mul_one,mul_assoc] using!
      ((((hasDerivAt_id' a).const_mul (w j)).exp).const_mul K).add_const (1-K)
  have hf : ‖f (y j) j‖ ≤ B (y j) :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (hc j).continuousOn
      (fun a _ => (hd a j).hasDerivWithinAt) (by simpa [B] using h0 j)
      hB (fun a ha => hb K hk a (Ico_subset_Icc_self ha)
        (hu a (Ico_subset_Icc_self ha)) j) (hy j)
  have he : K * Real.exp (w j * y j) = ‖f (y j) j‖ := div_mul_cancel₀ _
    (Real.exp_pos _).ne'
  change _ ≤ K * Real.exp (w j * y j) + (1-K) at hf
  exact (hu t ht s).trans (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith))

end Hubbard.Barrier

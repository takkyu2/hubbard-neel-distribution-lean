module

public import Hubbard.ClusterMean

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}


theorem axial_radial (hu : Direction u) (hv : Direction v) (hh : ‖u-v‖ ≤ h)
    (he : ‖u-v‖ ≤ ℓ) :
    |1-dot u v| ≤ 3*h*ℓ := by
  have hh' : ‖u-u‖ ≤ h := by
    rw [sub_self,norm_zero]
    exact (norm_nonneg _).trans hh
  have hh'' : ‖v-u‖ ≤ h := by rw [norm_sub_rev];exact hh
  rw [← dot_unit hu]
  exact (axial_step hu hv hh' hh'').trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) ((norm_nonneg _).trans hh)))

theorem radial_budget (hu : 0 < mag u) (hf : ∀ i ∈ I, Direction (f i))
    (hn : ∀ i ∈ I, 0 ≤ w₀ i) (hh : ℓ ≤ h) (hl : ∀ i ∈ I, ‖dir u-f i‖ ≤ ℓ) :
    |mean I w₀-dot (dir u) (blend I w₀ f)| ≤ mean I w₀*(3*h*ℓ) := by
  have he : mean I w₀-dot (dir u) (blend I w₀ f) =
      blend I w₀ (fun i => 1-dot (dir u) (f i)) := by
    rw [blend,dot_mean,← mean_sub,blend]
    apply mean_congr
    intro i _
    rw [dot_smul,smul_eq_mul,mul_sub,mul_one]
  rw [he,← Real.norm_eq_abs]
  apply blend_norm hn
  intro i hi
  rw [Real.norm_eq_abs]
  exact axial_radial (dir_unit hu) (hf i hi) ((hl i hi).trans hh) (hl i hi)

theorem radial_length (hu : 0 < mag u) (hf : ∀ i ∈ I, Direction (f i))
    (hn : ∀ i ∈ I, 0 ≤ w₀ i) (hh : ℓ ≤ h) (hl : ∀ i ∈ I, ‖dir u-f i‖ ≤ ℓ)
    (he : ‖u-blend I w₀ f‖ ≤ δ) :
    |mean I w₀-mag u| ≤ mean I w₀*(3*h*ℓ)+3*δ := by
  have hd : dot (dir u) u = mag u := by
    calc
      _ = dot (dir u) (mag u • dir u) := by rw [mag_dir]
      _ = _ := by rw [dot_smul,dot_unit (dir_unit hu),mul_one]
  have h₁ := (dot_step (dir_unit hu) _ _).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3))
  rw [hd,abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add (radial_budget hu hf hn hh hl) h₁)



theorem radial_error (hu : 0 < mag u) (hf : ∀ i ∈ I, Direction (f i))
    (hn : ∀ i ∈ I, 0 ≤ w₀ i) (hh : ℓ ≤ h) (hl : ∀ i ∈ I, ‖dir u-f i‖ ≤ ℓ)
    (he : ‖u-blend I w₀ f‖ ≤ δ) :
    ‖mean I w₀ • dir u-blend I w₀ f‖ ≤ mean I w₀*(3*h*ℓ)+4*δ := by
  have h₁ : ‖mean I w₀ • dir u-u‖ ≤ mean I w₀*(3*h*ℓ)+3*δ := by
    rw [show mean I w₀ • dir u-u = (mean I w₀-mag u) • dir u by rw [sub_smul,mag_dir],
      norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (dir_norm _)).trans
      (radial_length hu hf hn hh hl he)
  exact (two_norm h₁ he).trans_eq (by ring)

theorem direction_residual (hh : h ≤ 1/6) (hu : Direction u) (hv : Direction v)
    (ha : ‖u-p.a‖ ≤ h) (hb : ‖v-p.a‖ ≤ h) (he : ‖u-v‖ ≤ ℓ) :
    ‖lift p u-lift p v-(u-v)‖ ≤ 255*h*ℓ :=
  (lift_residual hh hu hv ha hb).trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans ha)))

theorem blend_residual (hu : Direction u) (hf : ∀ i ∈ I, Direction (f i))
    (hn : ∀ i ∈ I, 0 ≤ w₀ i) (hh : h ≤ 1/6) (hl : ∀ i ∈ I, ‖u-f i‖ ≤ ℓ)
    (ha : ‖u-p.a‖ ≤ h) (hb : ∀ i ∈ I, ‖f i-p.a‖ ≤ h) :
    ‖mean I w₀ • lift p u - blend I w₀ (fun i => lift p (f i)) -
        (mean I w₀ • u - blend I w₀ f)‖ ≤ mean I w₀*(255*h*ℓ) := by
  have h₀ := blend_norm (f:=fun i => lift p u-lift p (f i)-(u-f i))
    hn fun i hi => direction_residual hh hu (hf i hi) ha (hb i hi) (hl i hi)
  rw [blend_sub,blend_sub,blend_sub,blend_const,blend_const] at h₀
  exact h₀



theorem blend_projection (hu : 0 < mag u) (hf : ∀ i ∈ I, Direction (f i))
    (hn : ∀ i ∈ I, 0 ≤ w₀ i) (hlh : ℓ ≤ h) (hh : h ≤ 1/6)
    (hl : ∀ i ∈ I, ‖dir u-f i‖ ≤ ℓ) (he : ‖u-blend I w₀ f‖ ≤ δ)
    (ha : ‖dir u-p.a‖ ≤ h) (hb : ∀ i ∈ I, ‖f i-p.a‖ ≤ h) :
    ‖mean I w₀ • lift p (dir u) - blend I w₀ (fun i => lift p (f i))‖ ≤
      mean I w₀*(258*h*ℓ)+4*δ := by
  have h₁ := blend_residual (dir_unit hu) hf hn hh hl ha hb
  have h₂ := radial_error hu hf hn hlh hl he
  exact (norm_le_norm_sub_add _ (mean I w₀ • dir u-blend I w₀ f)).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))



theorem mean_residual (hi : I.Nonempty) (hu : Direction u) (hf : ∀ i ∈ I, Direction (f i))
    (hh : h ≤ 1/6) (hl : ∀ i ∈ I, ‖u-f i‖ ≤ ℓ)
    (ha : ‖u-p.a‖ ≤ h) (hb : ∀ i ∈ I, ‖f i-p.a‖ ≤ h) :
    ‖lift p u - mean I (fun i => lift p (f i)) - (u - mean I f)‖ ≤ 255*h*ℓ := by
  have h₀ := mean_norm (f:=fun i => lift p u-lift p (f i)-(u-f i))
    hi fun i hi => direction_residual hh hu (hf i hi) ha (hb i hi) (hl i hi)
  rw [mean_sub,mean_sub,mean_sub,mean_const hi,mean_const hi] at h₀
  exact h₀

theorem change_frame (hi : I.Nonempty) (hu : Direction u) (hf : ∀ i ∈ I, Direction (f i))
    (hh : h ≤ 1/6) (hl : ∀ i ∈ I, ‖u-f i‖ ≤ ℓ)
    (ha : ‖u-p.a‖ ≤ h) (hb : ∀ i ∈ I, ‖f i-p.a‖ ≤ h)
    (ha' : ‖u-q.a‖ ≤ h) (hb' : ∀ i ∈ I, ‖f i-q.a‖ ≤ h) :
    ‖lift q u - mean I (fun i => lift q (f i)) -
      (lift p u - mean I (fun i => lift p (f i)))‖ ≤ 510*h*ℓ :=
  (ball_pair (mean_residual hi hu hf hh hl ha' hb')
    (mean_residual hi hu hf hh hl ha hb)).trans_eq (by ring)


end Hubbard.Compass

module

public import Hubbard.RadialGain

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}


structure Precision (m h σ δ : ℝ) : Prop where
  pos : 0 < m
  upper : m ≤ 1
  size : 0 ≤ h
  cap : h ≤ m^2/1000000
  radius : 0 ≤ σ
  radius_le : σ ≤ h*m/256
  small : δ ≤ m*σ/100

theorem Precision.narrow (h₀ : Precision m h σ δ) : h ≤ 1/1000000 := by
  nlinarith only [h₀.cap,h₀.pos,h₀.upper]

theorem Precision.drift (h₀ : Precision m h σ δ) : 51*σ/m ≤ h/4 := by
  rw [div_le_iff₀ h₀.pos]
  linarith only [h₀.radius_le,h₀.radius]

theorem Precision.length (h₀ : Precision m h σ δ) : 34*σ ≤ m/2 := by
  linarith only [h₀.radius_le,h₀.pos,mul_le_mul_of_nonneg_right h₀.narrow h₀.pos.le]

theorem Precision.tiny (h₀ : Precision m h σ δ) : δ ≤ σ := by
  linarith only [h₀.small,h₀.radius,mul_le_mul_of_nonneg_right h₀.upper h₀.radius]

theorem Precision.cost (h₀ : Precision m h σ δ) {W : ℝ} (hW : m ≤ W) (hW' : W ≤ 4)
    (h₁ : W*x ≤ W*(258*h*(51*σ/m))+4*δ+((W-m)*σ+m*δ))
    (h₂ : y ≤ 510*h*(51*σ/m)+(x+δ)+δ) :
    y ≤ (1-m/8)*σ := by
  have hm := h₀.pos
  have hs := h₀.radius
  have ht : h*(51*σ/m) ≤ 51*m*σ/1000000 := by
    rw [← mul_div_assoc,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_right h₀.cap hs]
  have h₃ : W*(h*(51*σ/m)) ≤ 4*(51*m*σ/1000000) :=
    mul_le_mul hW' ht (mul_nonneg h₀.size (by positivity)) (by norm_num)
  have h₄ : (4+m+2*W)*δ ≤ 13*(m*σ/100) :=
    (mul_le_mul_of_nonneg_left h₀.small (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith [h₀.upper]) (by positivity))
  apply le_of_mul_le_mul_left _ (hm.trans_le hW)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (hm.le.trans hW),h₃,h₄,
    mul_le_mul_of_nonneg_right hW' (mul_nonneg hm.le hs),mul_nonneg hm.le hs]



structure Population (I : Finset ι) (p : Plane) (a : Vector) (f : ι → Vector)
    (w₀ : ι → ℝ) (u : Vector) (m h σ δ : ℝ) : Prop where
  prec : Precision m h σ δ
  patch : Cluster I p a f (h/2) σ
  floor : ∀ i ∈ I, m ≤ w₀ i
  top : mean I w₀ ≤ 4
  raw : ‖u-blend I w₀ f‖ ≤ δ

theorem Population.bottom (P : Population I p a f w₀ u m h σ δ) :
    m ≤ mean I w₀ := mean_lower P.patch.live P.floor

theorem Population.rough (P : Population I p a f w₀ u m h σ δ) :
    mean I w₀-34*σ ≤ mag u ∧ ∀ i ∈ I, ‖dir u-f i‖ ≤ 51*σ/m :=
  P.patch.rough (by linarith [P.prec.narrow]) P.prec.pos P.floor P.top P.raw P.prec.tiny

theorem Population.pos (P : Population I p a f w₀ u m h σ δ) : 0 < mag u := by
  linarith only [P.rough.1,P.prec.length,P.prec.pos,P.bottom]

theorem Population.central (P : Population I p a f w₀ u m h σ δ) :
    ‖dir u-p.a‖ ≤ 3*h/4 := by
  obtain ⟨i,hi⟩ := P.patch.live
  exact (two_norm ((P.rough.2 i hi).trans P.prec.drift)
    (P.patch.cap i hi)).trans_eq (by ring)

theorem Population.caps (P : Population I p a f w₀ u m h σ δ) (hq : ‖p.a-q.a‖ ≤ h/4) :
    ‖dir u-q.a‖ ≤ h ∧ ∀ i ∈ I, ‖f i-q.a‖ ≤ h := by
  refine ⟨(two_norm P.central hq).trans_eq (by ring),fun i hi => ?_⟩
  exact (two_norm (P.patch.cap i hi) hq).trans (by linarith only [P.prec.size])



/-- Uniform contraction including a change of frame and imprecise
centering. Both the measured mean and the output may have error δ. -/
theorem Population.contract (P : Population I p a f w₀ u m h σ δ) (hq : ‖p.a-q.a‖ ≤ h/4)
    (hc : ‖mean I (fun i => lift p (f i))-a‖ ≤ δ)
    (ht : ‖mean I (fun i => lift q (f i))-v‖ ≤ δ) :
    ‖lift q (dir u)-v‖ ≤ (1-m/8)*σ := by
  have hh : h ≤ 1/6 := by linarith only [P.prec.narrow]
  have he : 51*σ/m ≤ h := P.prec.drift.trans (by linarith only [P.prec.size])
  have hn : ∀ i ∈ I, 0 ≤ w₀ i := fun i hi => P.prec.pos.le.trans (P.floor i hi)
  have hp := P.caps (q:=p) (by rw [sub_self,norm_zero];linarith only [P.prec.size])
  obtain ⟨h₁,h₂⟩ := P.caps hq
  have h₃ := blend_projection P.pos P.patch.unit hn he hh P.rough.2 P.raw hp.1 hp.2
  have h₄ := floor_gain P.patch.live P.prec.pos.le P.floor P.patch.tight hc
  have h₅ := two_norm h₃ h₄
  rw [← smul_sub,norm_smul_of_nonneg (P.prec.pos.le.trans P.bottom)] at h₅
  have h₆ := change_frame P.patch.live (dir_unit P.pos) P.patch.unit hh P.rough.2
    hp.1 hp.2 h₁ h₂
  have h₇ := ball_pair (le_refl ‖lift p (dir u)-a‖) hc
  refine P.prec.cost P.bottom P.top h₅ ?_
  exact two_norm ((norm_le_norm_sub_add ..).trans (add_le_add h₆ h₇)) ht


end Hubbard.Compass

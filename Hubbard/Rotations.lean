module

public import Hubbard.ZWindow
public import Hubbard.Angular
public import Hubbard.Symmetrize

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace Rotations

open ZWindow Angular

def X : C(Direction,ℝ) := ⟨fun d => R * d.val.1.re,by fun_prop⟩
def Y : C(Direction,ℝ) := ⟨fun d => R * d.val.1.im,by fun_prop⟩
def Z : C(Direction,ℝ) := ⟨z,continuous_z⟩

theorem on_sphere (d : Direction) :
    d.val.1.re ^ 2 + d.val.1.im ^ 2 + d.val.2 ^ 2 = 1 := by
  have he := d.property
  rw [Complex.sq_norm,Complex.normSq_apply] at he
  simpa only [sq] using he

def tilt (t : ℝ) (d : Direction) : Direction :=
  ⟨(⟨Real.cos t * d.val.1.re - Real.sin t * d.val.2, d.val.1.im⟩,
      Real.sin t * d.val.1.re + Real.cos t * d.val.2),by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    linear_combination on_sphere d +
      (d.val.1.re^2 + d.val.2^2) * Real.cos_sq_add_sin_sq t⟩

def quarter (d : Direction) : Direction :=
  ⟨(Complex.I*d.val.1,d.val.2),by simpa [norm_mul] using d.property⟩

theorem continuous_tilt (t : ℝ) : Continuous (tilt t) := by
  unfold tilt
  apply Continuous.subtype_mk
  have he (a b : ℝ) : (⟨a,b⟩ : ℂ) = a + b*Complex.I := by apply Complex.ext <;> simp
  simp_rw [he]
  fun_prop

theorem continuous_quarter : Continuous quarter := by unfold quarter; fun_prop

theorem shifted_X (t : ℝ) (d : Direction) : X (tilt t d) = Real.cos t * X d - Real.sin t * Z d := by
  simp only [tilt,X,Z,z,ContinuousMap.coe_mk]
  ring

theorem shifted_Z (t : ℝ) (d : Direction) : Z (tilt t d) = Real.sin t * X d + Real.cos t * Z d := by
  simp only [tilt,X,Z,z,ContinuousMap.coe_mk]
  ring

theorem quarter_X (d : Direction) : X (quarter d) = -Y d := by
  simp [quarter,X,Y,Complex.mul_re]

variable {p : ProbabilityMeasure Direction}

theorem unchanged {g : Direction → Direction} (hg : Continuous g) (he : p.map g = p)
    {f : Direction → ℝ} (hf : Continuous f) :
    (∫ d, f (g d) ∂(p : Measure Direction)) = ∫ d, f d ∂(p : Measure Direction) := by
  rw [← integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable,
    ← ProbabilityMeasure.toMeasure_map,he]

theorem invariant (ht : ∀ t, p.map (tilt t) = p) (hq : p.map quarter = p) :
    Invariant (E (p : Measure Direction)) X Y Z R := by
  constructor
  · simp
  · ext d
    simp only [X,Y,Z,z,ContinuousMap.add_apply,ContinuousMap.pow_apply,ContinuousMap.coe_mk,
      ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    linear_combination R^2 * on_sphere d
  · intro t n
    have he := unchanged (continuous_tilt t) (ht t) (X * Z^n).continuous
    simpa only [E_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,
      ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,shifted_X,shifted_Z] using he
  intro n
  have he := unchanged continuous_quarter hq (X^2 * Z^n).continuous
  symm
  simpa only [E_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,quarter_X,neg_sq,
    show ∀ d, Z (quarter d) = Z d from fun _ => rfl] using he

theorem moments (ht : ∀ t, p.map (tilt t) = p) (hq : p.map quarter = p) (k : ℕ) :
    (∫ d, z d ^ k ∂(p : Measure Direction)) = unifMoment R k :=
  (invariant ht hq).moment k

end Rotations
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace Rotations

variable {F : Direction → State} {ω : State} {p : ProbabilityMeasure Direction}

theorem mix_map (h : Continuous F) (p : ProbabilityMeasure Direction)
    {g : Direction → Direction} (hg : Continuous g) :
    neelMixture F (p.map g) = neelMixture (F ∘ g) p := by
  funext w
  have hw : Continuous fun d => F d w := (continuous_apply w).comp h
  exact integral_map hg.measurable.aemeasurable hw.aestronglyMeasurable

theorem mix_rotate (F : Direction → State) (p : ProbabilityMeasure Direction) (q : Cell → ℂ) :
    neelMixture (rotate q ∘ F) p = rotate q (neelMixture F p) := by
  funext w
  simp only [neelMixture,Function.comp_apply,rotate,integral_const_mul]

theorem mix_phase (F : Direction → State) (p : ProbabilityMeasure Direction) (z : ℂ) :
    neelMixture (phase z ∘ F) p = phase z (neelMixture F p) := mix_rotate ..

theorem mix_gauge (F : Direction → State) (p : ProbabilityMeasure Direction) :
    neelMixture (gauge ∘ F) p = gauge (neelMixture F p) := mix_rotate ..

theorem mix_spin (h : Continuous F) (p : ProbabilityMeasure Direction) (a b : ℝ) :
    neelMixture (spin a b ∘ F) p = spin a b (neelMixture F p) := by
  funext w
  induction w generalizing F with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨i,c⟩ := s
    have hc (u) : Continuous (prependWord u ∘ F) :=
      continuous_pi fun v => (continuous_apply (u ++ v)).comp h
    have hh (u) : Integrable (fun d => spin a b (prependWord u (F d)) w) (p : Measure Direction) :=
      ((cont_spin a b w).comp (hc u)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi : Integrable (fun d => spin a b (F d) w) (p : Measure Direction) :=
      ((cont_spin a b w).comp h).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he (u) : (∫ d, spin a b (prependWord u (F d)) w ∂(p : Measure Direction)) =
        spin a b (prependWord u (neelMixture F p)) w := ih (hc u)
    have he' : (∫ d, spin a b (F d) w ∂(p : Measure Direction)) = spin a b (neelMixture F p) w :=
      ih h
    change (∫ d, spin a b (F d) ((i,c)::w) ∂(p : Measure Direction)) = _
    simp only [spin]
    rw [integral_add,integral_sub ((hh _).const_mul _) ((hh _).const_mul _)]
    · simp only [integral_const_mul,he,integral_sub hi ((hh _).const_mul _),he']
    · exact ((hh [(i,c)]).const_mul _).sub ((hh [(i,!c)]).const_mul _)
    · exact (hi.sub ((hh [(i,true),(i,false)]).const_mul _)).const_mul _

def turn (t : ℝ) (ω : State) :=
  gauge (spin (Real.cos (t/2)) (Real.sin (t/2)) (gauge ω))

theorem continuous_gauge : Continuous gauge := by unfold gauge rotate; fun_prop

theorem mix_turn (h : Continuous F) (p : ProbabilityMeasure Direction) (t : ℝ) :
    neelMixture (turn t ∘ F) p = turn t (neelMixture F p) := by
  change neelMixture (gauge ∘ spin (Real.cos (t/2)) (Real.sin (t/2)) ∘ gauge ∘ F) p = _
  rw [mix_gauge,mix_spin (continuous_gauge.comp h),mix_gauge]
  rfl

theorem gauge_phase (z : ℂ) (ω : State) : gauge (phase z ω) = phase z (gauge ω) := by
  funext w
  exact mul_left_comm ..

theorem turn_fixed (h : Isotropic ω) (t : ℝ) : turn t (gauge ω) = gauge ω := by
  rw [turn,gauge_twice,h.meridian _ _ (Real.cos_sq_add_sin_sq _)]

/-- Exactly the consequences of the extremal sphere classification used for a
rotation-invariant state. The measure is on directions of the staggered physical spin. -/
structure SphereFamily (F : Direction → State) : Prop where
  cont : Continuous F
  local_state : ∀ d, Local (F d)
  mean : ∀ d x, stagger x * ((corr (F d) x x).re - 1/2) = ZWindow.z d
  law : ∀ η, Square.Minimizes (1/2) 1 2 η → ∃ ν, neelMixture F ν = η
  unique : 0 < R → Function.Injective (neelMixture F)
  tilt_eq : 0 < R → ∀ t, F ∘ tilt t = turn t ∘ F
  quarter_eq : 0 < R → F ∘ quarter = phase Complex.I ∘ F

theorem SphereFamily.direction_law (h : SphereFamily F) (hi : Isotropic ω)
    (hp : neelMixture F p = gauge ω) (hR : 0 < R) :
    (∀ t, p.map (tilt t) = p) ∧ p.map quarter = p := by
  constructor
  · intro t
    apply h.unique hR
    rw [mix_map h.cont p (continuous_tilt _),h.tilt_eq hR,mix_turn h.cont,hp,turn_fixed hi]
  apply h.unique hR
  rw [mix_map h.cont p continuous_quarter,h.quarter_eq hR,mix_phase,hp,← gauge_phase,
    hi.azimuth _ Complex.norm_I]

theorem SphereFamily.moment (h : SphereFamily F) (hi : Isotropic ω)
    (hp : neelMixture F p = gauge ω) (k : ℕ) :
    (∫ d, ZWindow.z d ^ k ∂(p : Measure Direction)) = unifMoment R k := by
  rcases radius_nonneg.eq_or_lt with h0|hR
  · cases k <;> simp [ZWindow.z,unifMoment,← h0]
  obtain ⟨ht,hq⟩ := h.direction_law hi hp hR
  exact moments ht hq k

theorem heis_window (hs : SumRule) (h : SphereFamily F) (hm : HeisMin ω)
    (hi : Isotropic ω) (k : ℕ) :
    Tendsto (fun n => ZWindow.moment ω (Square.square n) k) atTop (𝓝 (unifMoment R k)) := by
  have hg := heis_to_square hm
  rw [even_fixed (hi.azimuth (-1) (by simp))] at hg
  obtain ⟨p,hp⟩ := h.law _ hg
  have he : bz (gauge ω) = ∫ d, ZWindow.z d ^ 2 ∂(p : Measure Direction) := by
    rw [gauge_bz,radius_identity hs hm hi,h.moment hi hp]
    norm_num [unifMoment]
  have ht := ZWindow.mixture_tendsto h.cont h.local_state h.mean hp hg.1 he k
  simpa only [ZWindow.gauge_invariant,h.moment hi hp] using ht

end Rotations
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace Rotations

def label (ω : State) : ℂ × ℝ := (amplitude ω, rho ω - 1/2)

def scale (r : ℝ) (d : Direction) : ℂ × ℝ := ((r:ℂ)*d.val.1,r*d.val.2)

theorem scale_inj {r : ℝ} (hr : 0 < r) : Function.Injective (scale r) := by
  intro u v h
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
    (congrArg Prod.fst h)) (mul_left_cancel₀ hr.ne' (congrArg Prod.snd h)))

theorem label_gauge (ω : State) : label (gauge ω) = label ω := by
  simp [label,amplitude,rho,gauge,rotate,wordPhase,ε]

theorem label_phase {ω : State} {d : Direction} (h : label ω = scale R d) :
    label (phase Complex.I ω) = scale R (quarter d) := by
  have he : amplitude ω = (R:ℂ) * d.val.1 := congrArg Prod.fst h
  have hr : rho (phase Complex.I ω) = rho ω :=
    congrArg Complex.re (phase_neutral Complex.norm_I _ [(0,true),(0,false)] (by simp [charge]))
  apply Prod.ext
  · simp only [label,phase_amplitude,he,scale,quarter]
    ring
  simp only [label,hr]
  exact congrArg Prod.snd h

theorem spin_amp {ω : State} (h : Local ω) (a b : ℝ) :
    amplitude (spin a b ω) =
      (a:ℂ)^2 * amplitude ω - (b:ℂ)^2 * conj (amplitude ω) +
      (a:ℂ)*b * (1-2*(rho ω : ℂ)) := by
  have hp : ω [(0,true)] = conj (ω [(0,false)]) := h.valid.conj [(0,false)]
  have he : conj (corr ω 0 0) = corr ω 0 0 := (h.valid.conj [(0,true),(0,false)]).symm
  have hz : (rho ω:ℂ) = corr ω 0 0 :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp he).symm
  rw [hz]
  simp [amplitude,spin,prependWord,hp,h.valid.unit,corr]

theorem label_rotation {ω : State} {d : Direction} (hw : Local ω) (he : label ω = scale R d)
    (t : ℝ) : label (spin (Real.cos (t/2)) (Real.sin (t/2)) ω) = scale R (tilt t d) := by
  let a := Real.cos (t/2)
  let b := Real.sin (t/2)
  have hu : a^2+b^2 = 1 := Real.cos_sq_add_sin_sq _
  have hc : Real.cos t = a^2-b^2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.cos_two_mul' (t/2)
  have hs : Real.sin t = 2*b*a := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.sin_two_mul (t/2)
  have hA : amplitude ω = (R:ℂ) * d.val.1 := congrArg Prod.fst he
  have hr : rho ω = R*d.val.2 + 1/2 := sub_eq_iff_eq_add.mp (congrArg Prod.snd he)
  change label (spin a b ω) = _
  apply Prod.ext
  · simp only [label,spin_amp hw,hA,hr,scale,tilt,hc,hs]
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
    · ring
    linear_combination R * d.val.1.im * hu
  simp only [label,spin_number hw hu,hA,hr,scale,tilt,hc,hs,Complex.re_ofReal_mul]
  linear_combination hu / 2

theorem label_turn {ω : State} {d : Direction} (hw : Local ω) (he : label ω = scale R d)
    (t : ℝ) : label (turn t ω) = scale R (tilt t d) := by
  rw [turn,label_gauge]
  exact label_rotation (ω := gauge ω) (hw.valid.rotate ε_norm) ((label_gauge ω).trans he) t

variable {F : Direction → State}

theorem equivariant (h : ∀ d, label (F d) = scale R d) (hr : 0 < R)
    {g : Direction → Direction} {τ : State → State}
    (hg : ∀ d, label (τ (F d)) = scale R (g d)) (ht : ∀ d, τ (F d) ∈ Set.range F) :
    F ∘ g = τ ∘ F := by
  funext d
  obtain ⟨u,hu⟩ := ht d
  have he := scale_inj hr ((hg d).symm.trans ((congrArg label hu.symm).trans (h u)))
  rw [Function.comp_apply,he,hu]
  rfl

theorem build_family (hc : Continuous F) (hl : ∀ d, Local (F d))
    (ha : ∀ d, amplitude (F d) = (R:ℂ) * d.val.1)
    (hz : ∀ d x, stagger x * ((corr (F d) x x).re - 1/2) = ZWindow.z d)
    (hm : ∀ η, Square.Minimizes (1/2) 1 2 η → ∃ ν, neelMixture F ν = η)
    (hu : 0 < R → Function.Injective (neelMixture F))
    (ht : ∀ t d, turn t (F d) ∈ Set.range F)
    (hq : ∀ d, phase Complex.I (F d) ∈ Set.range F) : SphereFamily F := by
  have he (d) : label (F d) = scale R d := by
    apply Prod.ext (ha d)
    have hh := hz d 0
    rw [stagger_zero,one_mul] at hh
    exact hh
  exact ⟨hc,hl,hz,hm,hu,
    fun hr t => equivariant he hr (fun d => label_turn (hl d) (he d) t) (ht t),
    fun hr => equivariant he hr (fun d => label_phase (he d)) hq⟩

end Rotations
end Hubbard

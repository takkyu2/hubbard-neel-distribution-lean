module

public import Hubbard.WindowScale
public import Hubbard.Fast

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron

/-- A window of side b n + 3, contained in the torus, below the inverse hopping ratio. -/
structure Mesoscopic (s : ℕ → Sample) (b : ℕ → ℕ) : Prop where
  large : Tendsto b atTop atTop
  fits : ∀ᶠ n in atTop, b n ≤ (s n).L
  cost : Tendsto (fun n => (b n + 3:ℝ)*(s n).rate) atTop (𝓝 0)

variable {s : ℕ → Sample} {b : ℕ → ℕ}

theorem Mesoscopic.strong (h : Mesoscopic s b) : Strong s := by
  refine ⟨tendsto_atTop_mono' atTop h.fits h.large,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.cost
      (fun n => (s n).rate_pos.le) (fun n => ?_)⟩
  apply le_mul_of_one_le_left (s n).rate_pos.le
  linarith [(Nat.cast_nonneg (α:=ℝ) (b n))]

theorem Mesoscopic.comp (h : Mesoscopic s b) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Mesoscopic (s ∘ f) (b ∘ f) := ⟨h.large.comp hf,hf.eventually h.fits,h.cost.comp hf⟩

theorem Mesoscopic.error (h : Mesoscopic s b) (a : ℕ) :
    Tendsto (fun n => (s n).windowError a (b n)) atTop (𝓝 (80/(a+3:ℝ))) := by
  have ht := (h.cost.const_mul 1638400).add ((h.strong.ratio.pow 2).const_mul 114688)
  simpa only [Sample.windowError,mul_assoc,add_assoc,zero_pow (by decide : 2 ≠ 0),mul_zero,
    add_zero] using ht.const_add (80/(a+3:ℝ))

theorem Mesoscopic.windows (h : Mesoscopic s b) (k : ℕ) :
    Tendsto (fun n => (s n).W (b n) k) atTop (𝓝 (unifMoment R k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply recover_eventual
  intro f hf
  obtain ⟨g,ω,hg,hm,hi,hb⟩ := local_limit _ (h.strong.comp hf)
  let u := (s ∘ f) ∘ g
  let c := (b ∘ f) ∘ g
  have hw : Mesoscopic u c := (h.comp hf).comp hg
  have hv : Tendsto (fun a : ℕ => 4*(k:ℝ)^2 * (80/(a+3:ℝ))) atTop (𝓝 0) := by
    have ha : Tendsto (fun a : ℕ => 80/(a+3:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using ha.const_mul (4*(k:ℝ)^2)
  have hp : 0 < ε/2 := by positivity
  obtain ⟨a,he,ha⟩ := ((hv.eventually (gt_mem_nhds (pow_pos hp 2))).and
    (Metric.tendsto_nhds.mp (heisenberg_moments hm hi k) _ (show 0 < ε/4 by positivity))).exists
  have ht := ((hw.error a).const_mul (4*(k:ℝ)^2)).eventually (gt_mem_nhds he)
  refine ⟨g,?_⟩
  filter_upwards [ht,hw.fits,hw.large.eventually (eventually_ge_atTop a),
    hw.strong.ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64)),
    Metric.tendsto_nhds.mp (hb a k) _ (show 0 < ε/4 by positivity)] with n hn hl hh hr hv'
  have he' := ((u n).moment_windows hh hl hr.le k).trans_lt hn
  change dist ((u n).W (c n) k) (unifMoment R k) < ε
  change dist ((u n).W a k) _ < _ at hv'
  have hx := (sq_lt_sq.mp he').trans_eq (abs_of_pos hp)
  rw [Real.dist_eq,abs_lt] at ha hv' ⊢
  rw [abs_lt] at hx
  constructor <;> linarith only [hx,ha,hv']


/-- No relative restriction on the two limiting parameters is needed for existence. -/
theorem Strong.mesoscopic (h : Strong s) : ∃ b, Mesoscopic s b := by
  let t (n : ℕ) := Real.sqrt (s n).rate
  have hp (n : ℕ) : 0 < t n := Real.sqrt_pos.mpr (s n).rate_pos
  have ht : Tendsto t atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using h.ratio.sqrt
  have hu : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hp⟩
  let b (n : ℕ) := min (s n).L ⌊(t n)⁻¹⌋₊
  refine ⟨b,?_,Eventually.of_forall fun _ => min_le_left _ _,?_⟩
  · apply tendsto_atTop.2
    intro a
    filter_upwards [h.volume.eventually (eventually_ge_atTop a),
      (tendsto_nat_floor_atTop.comp hu.inv_tendsto_nhdsGT_zero).eventually
        (eventually_ge_atTop a)] with n h₁ h₂ using le_min h₁ h₂
  · have hv : Tendsto (fun n => t n + 3*(s n).rate) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using ht.add (h.ratio.const_mul 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun n => mul_nonneg (by positivity) (s n).rate_pos.le) (fun n => ?_)
    have hb : (b n : ℝ) ≤ (t n)⁻¹ :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (inv_nonneg.mpr (hp n).le))
    rw [add_mul]
    apply add_le_add_left
    apply (mul_le_mul_of_nonneg_right hb (s n).rate_pos.le).trans_eq
    rw [← show t n ^ 2 = (s n).rate from Real.sq_sqrt (s n).rate_pos.le,sq,
      inv_mul_cancel_left₀ (hp n).ne']


/-- Mean square displacement, using the original electronic Born law. -/
def Sample.displacement (t : Sample) (a : ℕ) :=
  t.translated.E (fun z =>
    (Window.block (zSign t.G z.1) (t.win a) z.2 - zValue t.G z.1)^2)

theorem Sample.displacement_eq (t : Sample) (a : ℕ) :
    t.displacement a = t.W a 2 - t.Q/3 := by
  rw [t.Q_eq,mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  unfold M
  rw [zmoment _ _ _ t.gs.1]
  exact Window.deviation _ _ _

theorem Mesoscopic.second (h : Mesoscopic s b) :
    Tendsto (fun n => (s n).W (b n) 2) atTop (𝓝 (R^2/3)) := by
  have hw := h.windows 2
  norm_num [unifMoment] at hw
  exact hw

theorem Mesoscopic.criterion (h : Mesoscopic s b) :
    Tendsto (fun n => (s n).Q) atTop (𝓝 (R^2)) ↔
    Tendsto (fun n => (s n).displacement (b n)) atTop (𝓝 0) := by
  simp_rw [Sample.displacement_eq]
  constructor
  · intro hq
    simpa only [sub_self] using h.second.sub (hq.div_const 3)
  intro hd
  have hh := (h.second.sub hd).mul_const 3
  simpa only [sub_sub_cancel,sub_zero,div_mul_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] using hh

/-- It suffices to find one family of growing windows on each sequence. -/
def Coherence : Prop := ∀ u : ℕ → Sample, Strong u →
  ∃ a, Mesoscopic u a ∧ Tendsto (fun n => (u n).displacement (a n)) atTop (𝓝 0)

theorem coherence_iff : Coherence ↔ LowerComparison := by
  constructor
  · intro h u hu
    obtain ⟨a,ha,hd⟩ := h u hu
    rw [gamma_eq.1,(ha.criterion.mpr hd).liminf_eq]
    exact le_of_eq (by ring)
  intro h u hu
  obtain ⟨a,ha⟩ := hu.mesoscopic
  exact ⟨a,ha,ha.criterion.mp (scalar_of_lower h u hu)⟩

end Hubbard

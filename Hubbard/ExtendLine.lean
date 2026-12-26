module

public import Hubbard.FourierExtraction

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {σ τ ε ρ A B : ℝ} {f : ℝ → ℂ}
variable {c d : ℤ → ℂ} {b : ℤ → ℝ} {F : ℕ → ℝ → ℂ}
variable {m δ η : ℝ} {z w : ℂ} {t : ℝ}

def cap (m : ℝ) (z : ℂ) := ((m / max m ‖z‖ : ℝ):ℂ) * z

theorem cap_cont (hm : 0 < m) : Continuous (cap m) := by
  have h (z : ℂ) : max m ‖z‖ ≠ 0 := (hm.trans_le (le_max_left _ _)).ne'
  unfold cap
  fun_prop

theorem cap_bound (hm : 0 < m) (z : ℂ) : ‖cap m z‖ ≤ m := by
  rw [cap,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le

theorem cap_eq (hm : 0 < m) (hz : ‖z‖ ≤ m) : cap m z = z := by
  rw [cap,max_eq_left hz,div_self hm.ne',ofReal_one,one_mul]

def Interior (m δ : ℝ) (z w : ℂ) (t : ℝ) : Prop :=
  |t| ≤ 1 ∧ ∀ y : ℝ, |y| ≤ δ → ‖z + ((t+y:ℝ):ℂ)*w‖ ≤ m

theorem Interior.cap (ht : Interior m δ z w t) (hm : 0 < m) (hd : δ ≤ 1/2)
    (hy : |y| ≤ δ) :
    Trig.cap m (z + (Real.arcsin (Real.sin (t+y)):ℂ)*w) =
      z + (t:ℂ)*w + (y:ℂ)*w := by
  have ha := abs_le.mp ((abs_add_le t y).trans (add_le_add ht.1 (hy.trans hd)))
  rw [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]),
    cap_eq hm (ht.2 y hy),ofReal_add,add_mul,add_assoc]

def Approximates (δ ε : ℝ) : Prop :=
  ∀ {m M η : ℝ}, 0 < m → m < M → 0 < η → ∀ z w : ℂ,
    ∃ f : ℝ → ℂ, Envelope wave (tariff ε) f (total ε * M) ∧ (∀ t, ‖f t‖ ≤ M) ∧
      ∀ t, Interior m δ z w t → ‖f t - (z + (t:ℂ)*w)‖ ≤ η

theorem approximation (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ ε : ℝ, 0 < ε ∧ Approximates δ ε := by
  obtain ⟨ε,he,hf⟩ := smooth_sum hd
  refine ⟨ε,he,?_⟩
  intro m M η hm hM hη z w
  let g (t : ℝ) := cap m (z + (t:ℂ)*w)
  have hc : Continuous g := (cap_cont hm).comp
    (show Continuous (fun t : ℝ => z + (t:ℂ)*w) by fun_prop)
  obtain ⟨s,c,hp⟩ := approximate_complex g hc
    (lt_min hη (sub_pos.mpr hM))
  have hv (t : ℝ) : ‖synth s c t‖ ≤ M := by
    have hu := hp t
    have hh := norm_le_norm_add_norm_sub (g (Real.arcsin (Real.sin t))) (synth s c t)
    rw [norm_sub_rev] at hh
    have hg : ‖g (Real.arcsin (Real.sin t))‖ ≤ m := cap_bound hm _
    linarith only [hg,hh,hu.trans (min_le_right _ _)]
  obtain ⟨f,hb,hb',hh⟩ := hf s c (hm.trans hM).le hv
  refine ⟨f,hb,hb',fun t ht => hh (w:=w) (fun y hy => ?_)⟩
  have hr := (hp (t+y)).trans (min_le_left _ _)
  unfold g at hr
  rwa [ht.cap hm hd' hy] at hr

def Extended (m M δ ε : ℝ) (z w : ℂ) (f : ℝ → ℂ) : Prop :=
  (∀ t, Interior m δ z w t → f t = z + (t:ℂ)*w) ∧
    ∃ F : ℕ → ℝ → ℂ, TendstoUniformly F f atTop ∧
      ∀ n, Envelope wave (tariff ε) (F n) (total ε * M) ∧ ∀ t, ‖F n t‖ ≤ M

theorem Approximates.extend (h : Approximates δ ε) (he : 0 < ε)
    (hm : 0 < m) (hM : m < M) (z w : ℂ) :
    ∃ f, Extended m M δ ε z w f := by
  obtain ⟨r,_,hr,hl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose F hb hv hf using fun n => h hm hM (hr n) z w
  obtain ⟨f,u,hu,ht⟩ := extract he hb
  refine ⟨f,?_,F ∘ u,ht,fun n => ⟨hb (u n),hv (u n)⟩⟩
  intro t h'
  have hh := le_of_tendsto_of_tendsto'
    (((ht.tendsto_at t).sub_const (z+(t:ℂ)*w)).norm)
    (hl.comp hu.tendsto_atTop) (fun n => hf (u n) t h')
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

end Hubbard.Trig

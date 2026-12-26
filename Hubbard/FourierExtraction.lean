module

public import Hubbard.SinePolynomial

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {σ τ ε ρ A B : ℝ} {f : ℝ → ℂ}
variable {c d : ℤ → ℂ} {b : ℤ → ℝ} {F : ℕ → ℝ → ℂ}

def series (c : ℤ → ℂ) (t : ℝ) := ∑' k : ℤ, c k * wave k t

theorem Envelope.series (he : 0 ≤ ε) (hf : Envelope wave (tariff ε) f A) :
    ∃ c : ℤ → ℂ, f = Trig.series c ∧ ∀ k, ‖c k‖ ≤ A * (tariff ε k)⁻¹ := by
  have hA := hf.nonneg (wave_law he)
  obtain ⟨s,c,rfl,hc⟩ := hf.collapse (wave_law he)
  refine ⟨fun k => if k ∈ s then c k else 0,?_,?_⟩
  · funext t
    rw [Trig.series,tsum_eq_sum (s:=s) (by intro i hi;simp [hi])]
    exact sum_congr rfl fun i hi => by simp [hi]
  intro k
  dsimp only
  split
  · rw [← div_eq_mul_inv,le_div_iff₀ (by unfold tariff cost;positivity)]
    exact hc k (by assumption)
  rw [norm_zero]
  unfold tariff cost
  positivity

theorem sum_series (hb : Summable b) (hc : ∀ k, ‖c k‖ ≤ b k) (t : ℝ) :
    Summable fun k => c k * wave k t :=
  .of_norm <| .of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by simpa only [norm_mul,norm_wave,mul_one] using hc k) hb

theorem series_difference (hb : Summable b) (hc : ∀ k, ‖c k‖ ≤ b k)
    (hd : ∀ k, ‖d k‖ ≤ b k) (t : ℝ) :
    ‖series c t - series d t‖ ≤ ∑' k : ℤ, ‖c k - d k‖ := by
  rw [series,series,← (sum_series hb hc t).tsum_sub (sum_series hb hd t)]
  simp only [← sub_mul]
  apply le_trans (norm_tsum_le_tsum_norm ?_)
  · simp only [norm_mul,norm_wave,mul_one,le_refl]
  simp only [norm_mul,norm_wave,mul_one]
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun k =>
    (norm_sub_le _ _).trans (add_le_add (hc k) (hd k))) (hb.add hb)

theorem series_limit {u : ℕ → ℤ → ℂ} (hb : Summable b)
    (hu : ∀ n k, ‖u n k‖ ≤ b k) (hc : ∀ k, ‖c k‖ ≤ b k)
    (h : Tendsto u atTop (𝓝 c)) :
    TendstoUniformly (fun n => series (u n)) (series c) atTop := by
  have hs : Tendsto (fun n => ∑' k, ‖c k - u n k‖) atTop (𝓝 (∑' _k : ℤ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (hb.add hb)
    · intro k
      simpa only [sub_self,norm_zero] using
        ((tendsto_const_nhds (x:=c k)).sub (tendsto_pi_nhds.mp h k)).norm
    refine Eventually.of_forall fun n k => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hc k) (hu n k))
  rw [tsum_zero] at hs
  refine Metric.tendstoUniformly_iff.mpr fun δ hd => ?_
  filter_upwards [hs.eventually (gt_mem_nhds hd)] with n hn t
  rw [dist_eq_norm]
  exact (series_difference hb hc (hu n) t).trans_lt hn

theorem extract (he : 0 < ε) (hf : ∀ n, Envelope wave (tariff ε) (F n) A) :
    ∃ (f : ℝ → ℂ) (u : ℕ → ℕ), StrictMono u ∧ TendstoUniformly (F ∘ u) f atTop := by
  choose c hc hb using fun n => (hf n).series he.le
  let b := fun k => A * (tariff ε k)⁻¹
  have hs : Summable b := (cost_sum he).mul_left A
  let S (k : ℤ) := Metric.closedBall (0:ℂ) (b k)
  have hm (n : ℕ) : c n ∈ Set.univ.pi S := by
    intro k _
    simpa only [S,Metric.mem_closedBall,dist_zero_right] using hb n k
  obtain ⟨d,hd,u,hu,ht⟩ :=
    (isCompact_univ_pi (s:=S) (fun k => isCompact_closedBall _ _)).tendsto_subseq hm
  have h' (k) : ‖d k‖ ≤ b k := by
    simpa only [S,Metric.mem_closedBall,dist_zero_right] using hd k (Set.mem_univ k)
  refine ⟨series d,u,hu,?_⟩
  simpa only [Function.comp_def,hc] using series_limit hs (fun n => hb (u n)) h' ht

end Hubbard.Trig

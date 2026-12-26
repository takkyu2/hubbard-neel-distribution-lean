module

public import Hubbard.Quadratic
public import Hubbard.Fast

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron

/-- The side times the hopping ratio vanishes. The size variable L in Sample
    is the side minus three. -/
structure LinearRegime (s : ℕ → Sample) : Prop extends Strong s where
  scale : Tendsto (fun n => ((s n).L+3:ℝ) * (s n).rate) atTop (𝓝 0)

variable {s : ℕ → Sample}

theorem LinearRegime.of_side (hl : Tendsto (fun n => (s n).L) atTop atTop)
    (hr : Tendsto (fun n => ((s n).L+3:ℝ) * (s n).rate) atTop (𝓝 0)) : LinearRegime s := by
  refine ⟨⟨hl, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun n => (s n).rate_pos.le) (fun n => ?_)⟩,hr⟩
  apply le_mul_of_one_le_left (s n).rate_pos.le
  linarith [(Nat.cast_nonneg (α:=ℝ) (s n).L)]

theorem Fast.linear (h : Fast s) : LinearRegime s := by
  refine ⟨h.toStrong,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.scale
    (fun n => mul_nonneg (by positivity) (s n).rate_pos.le) (fun n => ?_)⟩
  apply mul_le_mul_of_nonneg_right _ (s n).rate_pos.le
  rw [volume_eq]
  nlinarith [(Nat.cast_nonneg (α:=ℝ) (s n).L)]

theorem linear_strict : ∃ s, LinearRegime s ∧ ¬Fast s := by
  have he (n : ℕ) : Even (2*n+1+3) := by rw [Nat.even_iff]; omega
  choose ψ hψ using fun n : ℕ => Electron.Square.nonempty (he n) 1 (XY.volume (2*n+1))
  let s (n : ℕ) : Sample := ⟨2*n+1,he n,1,XY.volume (2*n+1),one_pos,volume_pos _,ψ n,hψ n⟩
  refine ⟨s,LinearRegime.of_side ?_ ?_,?_⟩
  · exact tendsto_atTop_mono (f:=fun n : ℕ => n)
      (g:=fun n => 2*n+1) (fun n => by omega) tendsto_id
  · have hl : Tendsto (fun n => (s n).L) atTop atTop :=
      tendsto_atTop_mono (f:=fun n : ℕ => n)
        (g:=fun n => 2*n+1) (fun n => by omega) tendsto_id
    have hu : Tendsto (fun n => ((s n).L+3:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hl)
    refine (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hu |>.congr ?_
    intro n
    change 1 / ((s n).L+3:ℝ) = _ * (1/XY.volume (s n).L)
    rw [volume_eq]
    field_simp
  intro hf
  have hh := hf.scale
  have ht : ∀ n, XY.volume (s n).L * (s n).rate = 1 := by
    intro n
    change XY.volume (s n).L * (1/XY.volume (s n).L) = 1
    rw [mul_one_div,div_self (volume_pos _).ne']
  simp only [ht] at hh
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)

def Sample.linearError (s : Sample) := 983040*(s.L+3:ℝ)*s.rate + 114688*s.rate^2

theorem LinearRegime.cost (h : LinearRegime s) :
    Tendsto (fun n => (s n).linearError) atTop (𝓝 0) := by
  simpa only [Sample.linearError,mul_assoc,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using
    (h.scale.const_mul 983040).add ((h.ratio.pow 2).const_mul 114688)


theorem LinearRegime.lower (h : LinearRegime s) :
    R^2 ≤ liminf (fun n => (s n).Q) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall (fun n => (s n).Q_bound.2))).isCoboundedUnder_ge
  apply recover_eventual
  intro f hf
  obtain ⟨g,ω,hg,hm,hi,hb⟩ := local_limit _ (h.toStrong.comp hf)
  have ht := ((heisenberg_moments hm hi 2).sub inverse_side).const_mul 3
  norm_num [unifMoment] at ht
  rw [show 3 * (R^2 / 3) = R^2 by ring] at ht
  obtain ⟨b,hh⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  let u := (s ∘ f) ∘ g
  have hs : Strong u := (h.toStrong.comp hf).comp hg
  have hw := (((hb b 2).sub_const (40/(b+3:ℝ))).sub ((h.cost.comp hf).comp hg)).const_mul 3
  rw [sub_zero] at hw
  refine ⟨g,?_⟩
  filter_upwards [hw.eventually (lt_mem_nhds hh),hs.volume.eventually (eventually_ge_atTop b),
    hs.ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with n hn hl hr
  change c < 3*((u n).W b 2 - 40/(b+3:ℝ) - (u n).linearError) at hn
  change c ≤ (u n).Q
  rw [(u n).Q_eq]
  unfold Sample.linearError at hn
  linarith only [hn,(u n).strong_estimate hl hr.le]

theorem LinearRegime.scalar (h : LinearRegime s) : Tendsto (fun n => (s n).Q) atTop (𝓝 (R^2)) :=
  tendsto_of_le_liminf_of_limsup_le h.lower (upper_unconditional s h.toStrong)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (s n).Q_bound.2))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (s n).Q_bound.1))

theorem LinearRegime.moments (h : LinearRegime s) : MomentsOf s := h.toStrong.moments h.scalar

theorem LinearRegime.pair (h : LinearRegime s) (w : ∀ n, (s n).Attractive) :
    Tendsto (fun n => (s n).P (w n)) atTop (𝓝 (2 * R^2 / 3)) :=
  by
    rw [show 2 * R^2 / 3 = 2/3 * R^2 by ring]
    exact (h.scalar.const_mul (2/3)).congr fun n => ((s n).pair (w n)).symm

end Hubbard

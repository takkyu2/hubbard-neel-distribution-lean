module

public import Hubbard.ElectronicWindow
public import Hubbard.Heisenberg

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

theorem heis_moments : HeisMoments := fun _ hm hi => heisenberg_moments hm hi

theorem upper_unconditional (s : ℕ → Sample) (hs : Strong s) :
    limsup (fun n => (s n).Q) atTop ≤ R^2 := local_limit.upper heis_moments s hs

theorem scalar_of_lower (h : LowerComparison) : ScalarLimit :=
  local_limit.scalar heis_moments gamma_eq.1 h

theorem moments_of_lower (h : LowerComparison) : GlobalMoments :=
  local_limit.global heis_moments (scalar_of_lower h)

theorem scalar_of_comparison (h : FullComparison) : ScalarLimit := h.scalar weights_singleton

theorem moments_of_comparison (h : FullComparison) : GlobalMoments := moments_of_lower h.lower

structure Fast (s : ℕ → Sample) : Prop extends Strong s where
  scale : Tendsto (fun n => XY.volume (s n).L * (s n).rate) atTop (𝓝 0)

namespace Sample

def budget := fun s : Sample => 30*(s.L+3:ℝ)*Real.sqrt (560000*s.rate) + 64*s.rate

theorem side_volume (l : ℕ) : XY.volume l = (l+3:ℝ)^2 := by
  simp [XY.volume,Site,Coord,ZMod.card,sq]

theorem budget_eq (s : Sample) :
    s.budget = 30*Real.sqrt (560000*(XY.volume s.L*s.rate)) + 64*s.rate := by
  rw [budget,side_volume,mul_assoc 30,show 560000*((s.L+3:ℝ)^2 * s.rate) =
    (s.L+3:ℝ)^2 * (560000*s.rate) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

end Sample

variable {s : ℕ → Sample}

theorem Fast.cost (h : Fast s) : Tendsto (fun n => (s n).budget) atTop (𝓝 0) := by
  simp_rw [Sample.budget_eq]
  simpa using (((h.scale.const_mul 560000).sqrt).const_mul 30).add (h.ratio.const_mul 64)

theorem inverse_side : Tendsto (fun b : ℕ => 40/(b+3:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem Fast.lower (h : Fast s) :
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
  change c < 3*((u n).W b 2 - 40/(b+3:ℝ) - (u n).budget) at hn
  change c ≤ (u n).Q
  rw [(u n).Q_eq]
  unfold Sample.budget at hn
  linarith only [hn,(u n).whole_estimate hl hr.le]

theorem Fast.scalar (h : Fast s) : Tendsto (fun n => (s n).Q) atTop (𝓝 (R^2)) :=
  tendsto_of_le_liminf_of_limsup_le h.lower (upper_unconditional s h.toStrong)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (s n).Q_bound.2))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (s n).Q_bound.1))

def MomentsOf (s : ℕ → Sample) : Prop :=
  ∀ k, Tendsto (fun n => (s n).M k) atTop (𝓝 (unifMoment R k))

theorem Strong.moments (hs : Strong s) (hq : Tendsto (fun n => (s n).Q) atTop (𝓝 (R^2))) :
    MomentsOf s := by
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply recover_eventual
  intro f hf
  obtain ⟨g,ω,hg,hm,hi,hb⟩ := local_limit _ (hs.comp hf)
  let u := (s ∘ f) ∘ g
  have h2 : Tendsto (fun i => (u i).M 2) atTop (𝓝 (unifMoment R 2)) := by
    norm_num [unifMoment]
    apply (((hq.comp hf).comp hg).div_const 3).congr
    intro i
    change (u i).Q / 3 = _
    rw [(u i).Q_eq,mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  have hh := Window.transfer (W:=fun n => (u n).W) (M:=fun n => (u n).M)
    (fun b j => Eventually.of_forall (fun n => (u n).estimate b j)) hb
    (heisenberg_moments hm hi) h2 k
  exact ⟨g,Metric.tendsto_nhds.mp hh ε hε⟩

theorem Fast.moments (h : Fast s) : MomentsOf s := h.toStrong.moments h.scalar

theorem Fast.pair (h : Fast s) (w : ∀ n, (s n).Attractive) :
    Tendsto (fun n => (s n).P (w n)) atTop (𝓝 (2 * R^2 / 3)) :=
  by
    rw [show 2 * R^2 / 3 = 2/3 * R^2 by ring]
    exact (h.scalar.const_mul (2/3)).congr fun n => ((s n).pair (w n)).symm

end Hubbard

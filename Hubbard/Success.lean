module

public import Hubbard.LocalSpinBound
public import Hubbard.Endpoints

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron Electron.Readout

namespace Sample

def law (s : Sample) (p : ProbabilityMeasure Axis) :=
  outcomes s.G s.o s.v p

def chance (s : Sample) (p : ProbabilityMeasure Axis) (v : ℝ) :=
  (s.law p).real {r | v ≤ full r}

variable (s : Sample) {p : ProbabilityMeasure Axis} (hp : Mixed.Uniform p)
include hp

theorem law_prob : IsProbabilityMeasure (s.law p) := prob_outcomes s.G s.o s.v hp s.gs.1

theorem chance_lower (v : ℝ) : v * s.chance p v - 9/(4*volume s.L) ≤ s.Q :=
  success s.G s.o hp s.v s.gs.1 v

end Sample

/-- A probability estimate for the actual product measurement. No rate is required. -/
def LargeSignal (p : ProbabilityMeasure Axis) : Prop :=
  ∀ s : ℕ → Sample, Strong s → ∀ v : ℝ, 0 < v → v < R^2 →
    Tendsto (fun n => (s n).chance p v) atTop (𝓝 1)

variable {s : ℕ → Sample} {p : ProbabilityMeasure Axis}

theorem Strong.correction (hs : Strong s) :
    Tendsto (fun n => 9/(4*XY.volume (s n).L)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => ((s n).L:ℝ)+3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hs.volume)
  simp_rw [volume_eq]
  exact tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht).const_mul_atTop (by norm_num))

theorem LargeSignal.lower (h : LargeSignal p) (hp : Mixed.Uniform p) : LowerComparison := by
  intro s hs
  rw [gamma_eq.1,show 3*(R^2/3) = R^2 by ring]
  have hb := (isBoundedUnder_of_eventually_le
    (f:=atTop) (u:=fun n => (s n).Q) (Eventually.of_forall fun n => (s n).Q_bound.2)).isCoboundedUnder_ge
  apply le_of_forall_lt_imp_le_of_dense
  intro v hv
  by_cases h₀ : 0 < v
  · have ht := ((h s hs v h₀ hv).const_mul v).sub hs.correction
    rw [mul_one,sub_zero] at ht
    exact ht.liminf_eq.symm.trans_le (liminf_le_liminf
      (Eventually.of_forall fun n => (s n).chance_lower hp v) ht.isBoundedUnder_ge hb)
  exact (le_of_not_gt h₀).trans (le_liminf_of_le hb
    (Eventually.of_forall fun n => (s n).Q_bound.1))

theorem LargeSignal.complete (h : LargeSignal p) (hp : Mixed.Uniform p)
    (hl : 81/10000 ≤ R^2) : Problem.Complete :=
  Problem.complete_of_lower hl (h.lower hp)

end Hubbard

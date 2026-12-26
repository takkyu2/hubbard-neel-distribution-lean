module

public import Hubbard.Arbitrary
public import Hubbard.LinearRegime
public import Hubbard.Mesoscopic
public import Hubbard.Observables

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron

namespace Problem

theorem finite_identities : FiniteIdentities := by
  intro s
  exact ⟨s.singlet,s.singlet_att,fun _ => s.unique,fun _ => s.unique_att,s.pair,s.product_eta,
    fun _ ha => ⟨_,s.read_spin ha,s.read_eta ha⟩,_,s.read_charge⟩

theorem classification : Classification :=
  ⟨symmetric_exists,fun _ => SymMin.min,fun _ hm hi =>
    ⟨(spin_spectrum hm.1 hi).1,fun _ => gamma_each hm hi,heisenberg_moments hm hi⟩,
    weights_singleton,gamma_eq⟩

def expand (s : Sample) : Instance :=
  ⟨s.L,s.even,s.o,s.t,s.u,s.ht,s.hu,s.v,s.at_nonempty.some.val,s.gs,s.at_nonempty.some.2⟩

theorem expansion {s : ℕ → Sample} (h : Strong s) : Simultaneous (expand ∘ s) :=
  ⟨tendsto_atTop_mono (fun n => Nat.le_add_right (s n).L 3) h.volume,h.ratio⟩

theorem realized : Realized := by
  obtain ⟨s,h⟩ := strong_nonempty
  exact ⟨fun _ he o t u => ground_exists o (squareBox he) t u,_,expansion h⟩

variable {s : ℕ → Instance}
abbrev samples (s : ℕ → Instance) := fun n => (s n).sample

theorem Simultaneous.strong (h : Simultaneous s) : Strong (samples s) := by
  refine ⟨tendsto_atTop.2 fun k => ?_,h.2⟩
  filter_upwards [h.1.eventually (eventually_ge_atTop (k+3))] with n hn
  exact Nat.add_le_add_iff_right.mp hn

theorem expand_q (t : Sample) : (expand t).qV = t.Q := rfl

theorem comparison_iff : Comparison ↔ FullComparison := by
  constructor
  · intro h t ht
    have ha := h _ (expansion ht)
    simp only [Function.comp_apply,expand_q] at ha
    exact ha
  intro h t ht
  simp_rw [Instance.q_eq]
  exact h (samples t) ht.strong

theorem upper (h : Simultaneous s) : limsup (fun n => (s n).qV) atTop ≤ R^2 := by
  simp_rw [Instance.q_eq]
  exact upper_unconditional _ h.strong

theorem scalar_of_moments (h : MomentsOf (samples s)) : ScalarTargets s := by
  unfold ScalarTargets
  simp_rw [Instance.q_eq,Instance.p_eq]
  exact ⟨h.scalar,h.pair (fun n => (s n).negative)⟩

theorem moments_of_moments (hr : 0 < R) (h : MomentsOf (samples s)) : MomentTargets s := by
  unfold MomentTargets
  simp_rw [Instance.rep_eq,Instance.att_eq,Instance.charge_eq]
  have h0 : Direction (0,0,1) := by norm_num [Direction]
  refine ⟨fun a ha k => ⟨?_,?_,h.pseudo (fun n => (s n).negative) ha k⟩,
    h.cdw (fun n => (s n).negative),?_⟩
  · simpa using h.component ha (2*k)
  · simpa using h.component ha (2*k+1)
  simp_rw [Sample.component_eq _ h0]
  exact h.ratio hr


theorem distribution_of_moments (hr : 0 < R) (h : MomentsOf (samples s)) :
    DistributionTargets s hr := by
  constructor
  · intro a ha μ hm
    rw [← Weak.flat_pos hr]
    apply h.weak.congr
    intro n
    rcases hm with hp|hp
    · exact (show Measured _ _ _ from (s n).read_spin ha).unique (hp n)
    exact (show Measured _ _ _ from (s n).read_eta ha).unique (hp n)
  intro ν hn
  rw [← Weak.flat_pos (mul_pos (by norm_num : (0:ℝ)<2) hr)]
  exact h.weak_cdw.congr fun n => (show Measured _ _ _ from (s n).read_charge).unique (hn n)

variable {p : ProbabilityMeasure XY.Square.Direction}

theorem is_sphere (hp : Mixed.Uniform p) : IsSphere p := by
  intro a ha k
  have hh := Mixed.sphere_radial hp ha 1 k
  rw [one_smul,one_pow,one_mul,Mixed.sphere_power] at hh
  exact hh

theorem sphere_integral (p : ProbabilityMeasure XY.Square.Direction) (w : List Vector3) :
    (Mixed.sphere p w : ℂ) = integral p w := by
  unfold Mixed.sphere integral
  change ((∫ d, ((w.map Mixed.linear).prod) d ∂(p : Measure XY.Square.Direction) : ℝ) : ℂ) = _
  apply congrArg Complex.ofReal
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,ContinuousMap.mul_apply,ih]
    rfl

theorem mixed_of_moments (hp : Mixed.Uniform p) (hs : Simultaneous s)
    (h : MomentsOf (samples s)) : MixedLimits p s := by
  intro w
  rw [← sphere_integral]
  have hh := h.ordered hs.strong hp w
  exact ⟨hh.congr (fun n => ((s n).product_eq w).symm),
    hh.congr (fun n => (((s n).product_eta w).trans ((s n).product_eq w)).symm)⟩

theorem limits_of_moments (hr : 0 < R) {domain : (ℕ → Instance) → Prop}
    (hs : ∀ s, domain s → Simultaneous s) (h : ∀ s, domain s → MomentsOf (samples s)) :
    LimitTargets domain := by
  obtain ⟨p,hp⟩ := Mixed.uniform_of_family sphere_family symmetric_exists hr
  refine ⟨hr,p,is_sphere hp,fun s hd => ?_⟩
  have hm := h s hd
  exact ⟨scalar_of_moments hm,moments_of_moments hr hm,distribution_of_moments hr hm,
    mixed_of_moments hp (hs _ hd) hm⟩


def Linear (s : ℕ → Instance) : Prop :=
  Tendsto (fun n => (s n).side) atTop atTop ∧
  Tendsto (fun n => ((s n).side : ℝ) * (s n).ratio) atTop (𝓝 0)

theorem Linear.regime (h : Linear s) : LinearRegime (samples s) := by
  apply LinearRegime.of_side
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [h.1.eventually (eventually_ge_atTop (k+3))] with n hn
    exact Nat.add_le_add_iff_right.mp hn
  have ht := h.2
  simp only [Instance.side,Nat.cast_add,Nat.cast_ofNat] at ht
  exact ht

theorem linear_targets (hr : 0 < R) : LimitTargets Linear := by
  refine limits_of_moments hr (fun s h => ⟨h.1,h.regime.ratio⟩)
    (fun _ h => h.regime.moments)

theorem numerical_of_lower (hl : 81/10000 ≤ R^2) : Numerical :=
  ⟨hl,by linarith,by nlinarith [radius_nonneg]⟩

theorem complete_of_lower (hl : 81/10000 ≤ R^2) (h : LowerComparison) :
    Complete := by
  have hn := numerical_of_lower hl
  refine ⟨realized,finite_identities,classification,hn,?_,
    limits_of_moments hn.2.2 (fun _ hs => hs)
      (fun s hs => hs.strong.moments (scalar_of_lower h _ hs.strong))⟩
  apply comparison_iff.mpr
  intro t ht
  refine ⟨h t ht,?_⟩
  change _ ≤ 3 * gammaUpper
  rw [gamma_eq.2]
  exact (upper_unconditional t ht).trans_eq (by ring)

theorem complete_of_comparison (hl : 81/10000 ≤ R^2) (h : Comparison) : Complete :=
  complete_of_lower hl (comparison_iff.mp h).lower

theorem complete_iff : Complete ↔ 81/10000 ≤ R^2 ∧ Coherence := by
  constructor
  · rintro ⟨_,_,_,hn,h,_⟩
    exact ⟨hn.1,coherence_iff.mpr (comparison_iff.mp h).lower⟩
  exact fun h => complete_of_lower h.1 (coherence_iff.mp h.2)

end Problem
end Hubbard

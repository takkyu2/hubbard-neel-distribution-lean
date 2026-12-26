module

public import Hubbard.Endpoints
public import Hubbard.Positive
public import Hubbard.JointLower

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem

/-- The specification in Spec.lean, with no hypotheses. The numerical
Heisenberg estimate and the electronic lower comparison are both proved. -/
theorem complete : Complete :=
  complete_of_lower radius_lower Compass.Scaling.lowerComparison

theorem joint_comparison : Comparison := complete.2.2.2.2.1

theorem joint_limits : LimitTargets Simultaneous := complete.2.2.2.2.2

variable {s : ℕ → Instance}

theorem Simultaneous.targets (hs : Simultaneous s) :
    ScalarTargets s ∧ MomentTargets s ∧ DistributionTargets s radius_pos := by
  obtain ⟨_,_,_,h⟩ := joint_limits
  obtain ⟨hq,hm,hd,_⟩ := h s hs
  exact ⟨hq,hm,hd⟩

theorem Simultaneous.neel (hs : Simultaneous s) :
    Tendsto (fun n => (s n).qV) atTop (𝓝 (R^2)) ∧ 81/10000 ≤ R^2 :=
  ⟨hs.targets.1.1,radius_lower⟩

theorem Simultaneous.pair (hs : Simultaneous s) :
    Tendsto (fun n => (s n).pV) atTop (𝓝 (2*R^2/3)) ∧ 54/10000 ≤ 2*R^2/3 :=
  ⟨hs.targets.1.2,complete.2.2.2.1.2.1⟩

theorem Simultaneous.kurtosis (hs : Simultaneous s) :
    Tendsto (fun n => (s n).repMoment (0,0,1) 4 / (s n).repMoment (0,0,1) 2 ^ 2)
      atTop (𝓝 (9/5)) := hs.targets.2.1.2.2

theorem Simultaneous.spin_law (hs : Simultaneous s) (a : Vector3) (ha : UnitAxis a)
    (μ : ℕ → ProbabilityMeasure ℝ)
    (h : ∀ n, Spectral (s n).v ((s n).spin a) (μ n)) :
    Tendsto μ atTop (𝓝 (Weak.uniform R radius_pos)) :=
  hs.targets.2.2.1 a ha μ (Or.inl h)

theorem Simultaneous.pseudospin_law (hs : Simultaneous s) (a : Vector3) (ha : UnitAxis a)
    (μ : ℕ → ProbabilityMeasure ℝ)
    (h : ∀ n, Spectral (s n).w ((s n).pairDensity a) (μ n)) :
    Tendsto μ atTop (𝓝 (Weak.uniform R radius_pos)) :=
  hs.targets.2.2.1 a ha μ (Or.inr h)

theorem Simultaneous.charge_law (hs : Simultaneous s) (ν : ℕ → ProbabilityMeasure ℝ)
    (h : ∀ n, Spectral (s n).w (s n).staggeredCharge (ν n)) :
    Tendsto ν atTop (𝓝 (Weak.uniform (2*R) (mul_pos (by norm_num) radius_pos))) :=
  hs.targets.2.2.2 ν h

/-- The sphere law is chosen before the volume sequence and the ordered word. -/
theorem ordered_moments :
    ∃ p : ProbabilityMeasure XY.Square.Direction, IsSphere p ∧
      ∀ s : ℕ → Instance, Simultaneous s → MixedLimits p s := by
  obtain ⟨_,p,hp,h⟩ := joint_limits
  exact ⟨p,hp,fun s hs => (h s hs).2.2.2⟩

end Hubbard.Problem

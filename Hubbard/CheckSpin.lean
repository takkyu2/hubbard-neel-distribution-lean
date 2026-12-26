module

public import Hubbard.Challenge
public import Hubbard.UniqueMinimum

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix
namespace Hubbard.Interface
open HalfFilled
variable {m : ℕ} {o : HalfFilled.Order m} {t u : ℝ} {i : HalfFilled.Box}
  {v w : HalfFilled.Ket m} {A : HalfFilled.Operator m} {μ : ProbabilityMeasure ℝ}

theorem radius : HalfFilled.R = Hubbard.R := rfl

theorem minimum_iff {ω : State} : minimum ω ↔ HeisMin ω := Iff.rfl

theorem turn_eq (a b : ℝ) (ω : State) (w : Word Cell) :
    HalfFilled.turn a b ω w = XY.spin a b ω w := by
  induction w generalizing ω with
  | nil => rfl
  | cons ib w ih =>
    obtain ⟨x,c⟩ := ib
    rw [HalfFilled.turn,XY.spin]
    simp only [ih]
    rfl

theorem isotropic_iff {ω : State} : isotropic ω ↔ Isotropic ω := by
  have eq (a b : ℝ) : HalfFilled.turn a b ω = XY.spin a b ω := funext (turn_eq a b ω)
  simp only [isotropic,eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.azimuth,h.meridian⟩⟩

theorem bragg_iff {ω : State} {ν : Measure Zone} :
    HalfFilled.spectrum ω ν ↔ Spectrum (xx ω 0) ν := Iff.rfl

theorem weights_eq : HalfFilled.weights = Hubbard.weights := by
  ext x
  simp only [HalfFilled.weights,Hubbard.weights,Set.mem_ofPred_eq,
    minimum_iff,isotropic_iff,bragg_iff,Problem.symmetric_iff,and_assoc]
  rfl

theorem spin_claim : SpinClaim := by
  rw [SpinClaim,weights_eq,radius,weights_singleton,csInf_singleton,csSup_singleton]
  simp only [minimum_iff,isotropic_iff,bragg_iff]
  exact ⟨Problem.unique_minimum,fun _ hm hi => (spin_spectrum hm.1 hi).1,by trivial,by trivial,by trivial⟩

end Hubbard.Interface

module

public import Hubbard.UniqueSphere

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem
open XY.Square Mixed Rotations Set Algebra Submodule
variable {p q : ProbabilityMeasure Direction}

/-- Every isotropic translation-invariant minimum uses the very same
sphere measure, in the physical normalization. -/
theorem IsSphere.mixture (h : IsSphere p) {F : Direction → XY.State}
    (hF : SphereFamily F) {ω : XY.State} (hm : HeisMin ω) (hi : Isotropic ω) :
    neelMixture F p = gauge ω := by
  have hg := heis_to_square hm
  rw [even_fixed (hi.azimuth _ (by simp))] at hg
  obtain ⟨ν,hν⟩ := hF.law _ hg
  obtain ⟨ht,hq⟩ := hF.direction_law hi hν radius_pos
  rwa [h.unique (is_sphere (p:=ν) ⟨ht,hq⟩)]

theorem minimum_unique {ω η : XY.State}
    (hw : HeisMin ω) (hi : Isotropic ω) (he : HeisMin η) (hj : Isotropic η) : ω = η := by
  obtain ⟨p,hp,_⟩ := sphere_unique
  obtain ⟨F,hF⟩ := sphere_family
  have h := congrArg gauge ((hp.mixture hF hw hi).symm.trans (hp.mixture hF he hj))
  rwa [gauge_twice,gauge_twice] at h

theorem unique_minimum : ∃! ω : XY.State, HeisMin ω ∧ Isotropic ω := by
  obtain ⟨ω,hω⟩ := symmetric_exists
  exact ⟨ω,⟨hω.min,hω.iso⟩,fun _ h => minimum_unique h.1 h.2 hω.min hω.iso⟩

theorem unique_symmetric : ∃! ω, SymMin ω := by
  obtain ⟨ω,hω⟩ := symmetric_exists
  exact ⟨ω,hω,fun _ h => minimum_unique h.min h.iso hω.min hω.iso⟩

theorem symmetric_iff {ω : XY.State} : SymMin ω ↔ HeisMin ω ∧ Isotropic ω := by
  refine ⟨fun h => ⟨h.min,h.iso⟩,?_⟩
  rintro ⟨hm,hi⟩
  obtain ⟨η,hη⟩ := symmetric_exists
  rwa [minimum_unique hm hi hη.min hη.iso]

theorem IsSphere.electronic (h : IsSphere p) {s : ℕ → Instance} (hs : Simultaneous s) :
    MixedLimits p s := by
  obtain ⟨q,hq,hlim⟩ := ordered_moments
  rw [h.unique hq]
  exact hlim s hs

/-- The local compactness step no longer needs a subsequence. -/
theorem fixed_window {ω : XY.State} (hw : HeisMin ω) (hi : Isotropic ω)
    {s : ℕ → Sample} (hs : Strong s) (b k : ℕ) :
    Tendsto (fun n => (s n).W b k) atTop (𝓝 (ZWindow.moment ω (square b) k)) := by
  intro U hU
  apply recover_eventual
  intro f hf
  obtain ⟨g,η,_,hm,hj,ht⟩ := local_limit _ (hs.comp hf)
  rw [minimum_unique hm hj hw hi] at ht
  exact ⟨g,(ht b k).eventually hU⟩

end Hubbard.Problem

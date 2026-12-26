module

public import Hubbard.SurfaceLaw
public import Hubbard.UniqueMinimum
public import Hubbard.SphereProjections

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem
open XY.Square Mixed Rotations Set Algebra Submodule
variable {p q : ProbabilityMeasure Direction}
open scoped Pointwise

/-- The reference probability is the normalized surface measure on the
unit sphere, and the integrand uses physical radius R. -/
def surfaceMoment (as : List Vector3) : ℂ :=
  ((∫ d : UnitShell, (as.map (fun a => R * inner ℝ (coords a) d.val)).prod
    ∂(normalizedSurface : Measure UnitShell) : ℝ) : ℂ)

theorem surface_integral (as : List Vector3) :
    integral uniformSphere as = surfaceMoment as := by
  have hc : Continuous (fun d => (as.map fun a => Problem.projection a d).prod) := by
    induction as with
    | nil => exact continuous_const
    | cons a as ih => exact (linear a).continuous.mul ih
  unfold integral surfaceMoment uniformSphere
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map continuous_directionOf.measurable.aemeasurable hc.aestronglyMeasurable]
  simp_rw [projection_inner,embed_directionOf]

theorem Simultaneous.surface_moments {s : ℕ → Instance} (hs : Simultaneous s)
    (as : List Vector3) :
    Tendsto (fun n => (s n).product as) atTop (𝓝 (surfaceMoment as)) ∧
    Tendsto (fun n => (s n).pseudoProduct as) atTop (𝓝 (surfaceMoment as)) := by
  rw [← surface_integral]
  exact isSphere_surface.electronic hs as

theorem heisenberg_surface :
    ∃ F : Direction → XY.State, SphereFamily F ∧
      ∀ ω : XY.State, HeisMin ω → Isotropic ω →
        neelMixture F uniformSphere = gauge ω := by
  obtain ⟨F,hF⟩ := sphere_family
  exact ⟨F,hF,fun _ hm hi => isSphere_surface.mixture hF hm hi⟩

theorem surface_projection {a : Vector3} (ha : UnitAxis a) :
    normalizedSurface.map (fun d => R * inner ℝ (coords a) d.val) =
      Weak.uniform R radius_pos := by
  rw [← isSphere_surface.pushforward ha]
  have h : (fun d : UnitShell => R * inner ℝ (coords a) d.val) =
      Problem.projection a ∘ directionOf := by
    funext d
    rw [Function.comp_apply,projection_inner,embed_directionOf]
  apply ProbabilityMeasure.toMeasure_injective
  have hc : Continuous (Problem.projection a) := (linear a).continuous
  rw [h,uniformSphere,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,Measure.map_map hc.measurable continuous_directionOf.measurable]

end Hubbard.Problem

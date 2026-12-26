module

public import Hubbard.SurfaceMeasure

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem
open XY.Square Mixed Rotations Set Algebra Submodule
variable {p q : ProbabilityMeasure Direction}
open scoped Pointwise

theorem cone_preimage (O : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (s : Set Direction) :
    Ioo (0:ℝ) 1 • (embed '' (turnBy O ⁻¹' s)) =
      O ⁻¹' (Ioo (0:ℝ) 1 • (embed '' s)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,_,⟨d,hd,rfl⟩,rfl⟩ := Set.mem_smul.mp hx
    exact Set.mem_smul.mpr ⟨a,ha,_,⟨turnBy O d,hd,embed_turnBy O d⟩,(map_smul O a _).symm⟩
  intro hx
  obtain ⟨a,ha,_,⟨d,hd,rfl⟩,he⟩ := Set.mem_smul.mp (show O x ∈ _ from hx)
  have hh : turnBy O (turnBy O.symm d) = d := by
    apply embed_injective
    rw [embed_turnBy,embed_turnBy,O.apply_symm_apply]
  refine Set.mem_smul.mpr ⟨a,ha,_,⟨turnBy O.symm d,?_,rfl⟩,?_⟩
  · change turnBy O (turnBy O.symm d) ∈ s
    rwa [hh]
  apply O.injective
  rw [map_smul,← embed_turnBy,hh,he]

theorem uniformSphere_orthogonal (O : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) :
    uniformSphere.map (turnBy O) = uniformSphere := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  have hm := (continuous_turnBy O).measurable
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hm hs,
    uniformSphere_apply (hm hs),uniformSphere_apply hs,cone_preimage,
    O.measurePreserving.measure_preimage_emb O.toHomeomorph.measurableEmbedding]

def realTilt (t : ℝ) : Euclidean3 →ₗᵢ[ℝ] Euclidean3 where
  toFun x := coords (Real.cos t * x 0 - Real.sin t * x 2, x 1,
    Real.sin t * x 0 + Real.cos t * x 2)
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [coords] <;> ring
  map_smul' := by
    intro r x
    ext i
    fin_cases i <;> simp [coords] <;> ring
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,coords]
    linear_combination (x 0 ^ 2 + x 2 ^ 2) * Real.cos_sq_add_sin_sq t

def realQuarter : Euclidean3 →ₗᵢ[ℝ] Euclidean3 where
  toFun x := coords (-x 1,x 0,x 2)
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [coords]
    ring
  map_smul' := by
    intro r x
    ext i
    fin_cases i <;> simp [coords]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,coords,add_comm]

theorem realize_tilt (t : ℝ) :
    turnBy ((realTilt t).toLinearIsometryEquiv rfl) = tilt t := by
  funext d
  rfl

theorem realize_quarter :
    turnBy (realQuarter.toLinearIsometryEquiv rfl) = quarter := by
  funext d
  apply Subtype.ext
  change (⟨-d.val.1.im, d.val.1.re⟩, d.val.2) = (Complex.I*d.val.1,d.val.2)
  refine Prod.ext ?_ rfl
  apply Complex.ext <;> simp

theorem sphere_iff_orthogonal :
    IsSphere p ↔ ∀ O, p.map (turnBy O) = p := by
  refine ⟨fun h => h.orthogonal,fun h => is_sphere ⟨?_,?_⟩⟩
  · intro t
    rw [← realize_tilt]
    exact h _
  rw [← realize_quarter]
  exact h _

theorem isSphere_surface : IsSphere uniformSphere :=
  sphere_iff_orthogonal.mpr uniformSphere_orthogonal

theorem IsSphere.surface (h : IsSphere p) : p = uniformSphere :=
  h.unique isSphere_surface

end Hubbard.Problem

module

public import Hubbard.OrthogonalSphere

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem
open XY.Square Mixed Rotations Set Algebra Submodule
variable {p q : ProbabilityMeasure Direction}
open scoped Pointwise

abbrev UnitShell := Metric.sphere (0 : Euclidean3) 1

def directionOf (x : UnitShell) : Direction :=
  ⟨(⟨x.val 0,x.val 1⟩, x.val 2), by
    have ht : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.property
    have hh : ‖x.val‖^2 = 1 := by rw [ht,one_pow]
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at hh
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simpa only [sq] using! hh⟩

theorem continuous_directionOf : Continuous directionOf := by
  have h (i : Fin 3) : Continuous fun x : UnitShell => x.val i :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  unfold directionOf
  apply Continuous.subtype_mk
  have he (a b : ℝ) : (⟨a,b⟩ : ℂ) = a + b*Complex.I := by apply Complex.ext <;> simp
  simp_rw [he]
  exact ((Complex.continuous_ofReal.comp (h 0)).add
    ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)).prodMk (h 2)

theorem embed_directionOf (x : UnitShell) : embed (directionOf x) = x.val :=
  coords_components x.val

theorem embed_injective : Function.Injective embed := by
  intro d e he
  have h (i : Fin 3) := congrArg (fun x : Euclidean3 => x i) he
  exact Subtype.ext (Prod.ext (Complex.ext (h 0) (h 1)) (h 2))

def shellOf (d : Direction) : UnitShell := ⟨embed d,by
  rw [Metric.mem_sphere,dist_zero_right]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [embed_unit,one_pow])⟩

theorem direction_shell (d : Direction) : directionOf (shellOf d) = d :=
  embed_injective (embed_directionOf _)

abbrev surface := (volume : Measure Euclidean3).toSphere

/-- Normalized spherical surface measure, using Euclidean volume. -/
def normalizedSurface : ProbabilityMeasure UnitShell :=
  ⟨(surface univ)⁻¹ • surface, by
    constructor
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (mt Measure.measure_univ_eq_zero.mp
      (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)⟩

def uniformSphere : ProbabilityMeasure Direction := normalizedSurface.map directionOf

theorem uniformSphere_apply {s : Set Direction} (hs : MeasurableSet s) :
    (uniformSphere : Measure Direction) s =
      (surface univ)⁻¹ * (↑(Module.finrank ℝ Euclidean3) *
        volume (Ioo (0:ℝ) 1 • (embed '' s))) := by
  have he : Subtype.val '' (directionOf ⁻¹' s) = embed '' s := by
    ext x
    constructor
    · rintro ⟨d,h,rfl⟩
      exact ⟨directionOf d,h,embed_directionOf d⟩
    rintro ⟨d,h,rfl⟩
    exact ⟨shellOf d,show directionOf (shellOf d) ∈ s by rwa [direction_shell],rfl⟩
  rw [uniformSphere,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply continuous_directionOf.measurable hs]
  change ((surface univ)⁻¹ • surface) (directionOf ⁻¹' s) = _
  rw [smul_apply,smul_eq_mul,Measure.toSphere_apply' _ (continuous_directionOf.measurable hs),he]

end Hubbard.Problem

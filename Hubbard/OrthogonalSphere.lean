module

public import Hubbard.UniqueSphere

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem
open XY.Square Mixed Rotations Set Algebra Submodule
variable {p q : ProbabilityMeasure Direction}

abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)

def coords (a : Vector3) : Euclidean3 := WithLp.toLp 2 ![a.1,a.2.1,a.2.2]
def components (x : Euclidean3) : Vector3 := (x 0,x 1,x 2)
def embed (d : Direction) : Euclidean3 := coords (d.val.1.re,d.val.1.im,d.val.2)

theorem coords_components (x : Euclidean3) : coords (components x) = x := by
  ext i
  fin_cases i <;> rfl

theorem continuous_embed : Continuous embed := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem axis_length (a : Vector3) : UnitAxis a ↔ ‖coords a‖^2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

theorem embed_unit (d : Direction) : ‖embed d‖^2 = 1 :=
  (axis_length _).mp (on_sphere d)

theorem projection_inner (a : Vector3) (d : Direction) :
    Problem.projection a d = R * inner ℝ (coords a) (embed d) := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply]
  change a.1 * (R*d.val.1.re) + a.2.1 * (R*d.val.1.im) + a.2.2 * (R*d.val.2) =
    R * (a.1*d.val.1.re + a.2.1*d.val.1.im + a.2.2*d.val.2)
  ring

def turnBy (O : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (d : Direction) : Direction :=
  ⟨(⟨O (embed d) 0, O (embed d) 1⟩, O (embed d) 2), by
    have ht : ‖O (embed d)‖^2 = 1 := by rw [O.norm_map,embed_unit]
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three] at ht
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simpa only [sq] using! ht⟩

theorem embed_turnBy (O : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) (d : Direction) :
    embed (turnBy O d) = O (embed d) := coords_components _

theorem continuous_turnBy (O : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) :
    Continuous (turnBy O) := by
  have h (i : Fin 3) : Continuous fun d => O (embed d) i :=
    (PiLp.continuous_apply 2 _ i).comp (O.continuous.comp continuous_embed)
  unfold turnBy
  apply Continuous.subtype_mk
  have he (a b : ℝ) : (⟨a,b⟩ : ℂ) = a + b*Complex.I := by apply Complex.ext <;> simp
  simp_rw [he]
  exact ((Complex.continuous_ofReal.comp (h 0)).add
    ((Complex.continuous_ofReal.comp (h 1)).mul continuous_const)).prodMk (h 2)

theorem IsSphere.orthogonal (h : IsSphere p) (O : Euclidean3 ≃ₗᵢ[ℝ] Euclidean3) :
    p.map (turnBy O) = p := by
  refine IsSphere.unique ?_ h
  intro a ha k
  let b := components (O.symm (coords a))
  have hb : UnitAxis b := by
    rw [axis_length,show coords b = _ from coords_components _,O.symm.norm_map]
    exact (axis_length a).mp ha
  have he (d : Direction) : Problem.projection a (turnBy O d) = Problem.projection b d := by
    rw [projection_inner,projection_inner,embed_turnBy,show coords b = _ from coords_components _,
      ← O.inner_map_map (O.symm (coords a)) (embed d),O.apply_symm_apply]
  have hc : Continuous (fun d => (Problem.projection a d)^k) := (linear a).continuous.pow k
  rw [ProbabilityMeasure.toMeasure_map,integral_map (continuous_turnBy O).measurable.aemeasurable
    hc.aestronglyMeasurable]
  simp_rw [he]
  exact h b hb k

end Hubbard.Problem

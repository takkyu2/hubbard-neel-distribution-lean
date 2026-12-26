module

public import Hubbard.Answer

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem
open XY.Square Mixed Rotations Set Algebra Submodule
variable {p q : ProbabilityMeasure Direction}

theorem IsSphere.powers (h : IsSphere p) (k : ℕ) (a : Vector3) (ha : UnitAxis a) :
    sphere p (List.replicate k a) = unifMoment R k := by
  rw [sphere_power]
  exact h a ha k

theorem IsSphere.words (h : IsSphere p) (g : IsSphere q) (w : List Vector3) :
    sphere p w = sphere q w := by
  let D (v : List Vector3) := sphere p v - sphere q v
  have hs : Symmetric D := by
    constructor
    · intro v v' hv
      unfold D
      rw [sphere_perm hv,sphere_perm (p:=q) hv]
    intro a b t u
    unfold D
    rw [sphere_linear,sphere_linear]
    ring
  apply sub_eq_zero.mp
  apply hs.polarize _ w
  intro k a
  obtain ⟨r,b,hb,rfl⟩ := radial a
  unfold D
  rw [sub_eq_zero,sphere_power,sphere_power,scale_linear]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]
  rw [← sphere_power,← sphere_power,h.powers k b hb,g.powers k b hb]

theorem distinguish_axes :
    (Algebra.adjoin ℝ (Set.range linear)).SeparatesPoints := by
  intro d e hde
  have hh : ∃ a, linear a d ≠ linear a e := by
    by_contra! he
    have hx := he (1,0,0)
    have hy := he (0,1,0)
    have hz := he (0,0,1)
    simp only [linear_apply,one_mul,zero_mul,add_zero,zero_add] at hx hy hz
    apply hde
    have hp := radius_pos.ne'
    exact Subtype.ext (Prod.ext (Complex.ext (mul_left_cancel₀ hp hx)
      (mul_left_cancel₀ hp hy)) (mul_left_cancel₀ hp hz))
  obtain ⟨a,ha⟩ := hh
  exact ⟨_,⟨linear a,Algebra.subset_adjoin ⟨a,rfl⟩,rfl⟩,ha⟩

theorem dense_axes :
    Dense (↑(span ℝ (Submonoid.closure (range linear) : Set C(Direction,ℝ))) :
      Set C(Direction,ℝ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Algebra.adjoin_eq_span]
  exact congrArg (fun A : Subalgebra ℝ C(Direction,ℝ) => A.toSubmodule)
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ distinguish_axes)

theorem axis_word {f : C(Direction,ℝ)} (h : f ∈ Submonoid.closure (range linear)) :
    ∃ w : List Vector3, (w.map linear).prod = f := by
  induction h using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact ⟨[a],by simp⟩
  | one => exact ⟨[],rfl⟩
  | mul f g _ _ hf hg =>
    obtain ⟨w,rfl⟩ := hf
    obtain ⟨v,rfl⟩ := hg
    exact ⟨w++v,by simp⟩

theorem IsSphere.unique (h : IsSphere p) (g : IsSphere q) : p = q := by
  have he : Angular.E (p : Measure Direction) = Angular.E (q : Measure Direction) := by
    apply ContinuousLinearMap.ext_on dense_axes
    intro f hf
    obtain ⟨w,rfl⟩ := axis_word hf
    exact h.words g w
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact DFunLike.congr_fun he f.toContinuousMap

theorem sphere_unique : ∃! p, IsSphere p := by
  obtain ⟨p,hp,_⟩ := ordered_moments
  exact ⟨p,hp,fun _ hq => hq.unique hp⟩

theorem IsSphere.symmetry (h : IsSphere p) : Uniform p := by
  obtain ⟨ν,hν⟩ := uniform_of_family sphere_family symmetric_exists radius_pos
  rwa [h.unique (is_sphere hν)]

end Hubbard.Problem

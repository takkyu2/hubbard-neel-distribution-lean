module

public import Hubbard.RayCost

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

variable {a b C x y z : ℝ} {u w d : Space X → ℝ} (v : Ket X)

def meanTest (p : ProbabilityMeasure Axis) (u d : Space X → ℝ) :=
  ∫ r, test G o v p u d r ∂base X p

def squareCost (μ : Measure (Space X)) (C a : ℝ) (u w : Space X → ℝ) :=
  C*a*(∫ x, u x ^ 2 ∂μ) + C*(a⁻¹+1)*∫ x, (u x-w x)^2 ∂μ

theorem mean_diff (h : MeasurePreserving opposite (ref p) (ref p)) (ha : 0 < a)
    (cu : Continuous u) (cw : Continuous w) (cd : Continuous d) (hd : ∀ r, |d r| ≤ C) :
    |meanTest G o v p u d - meanTest G o v p w d| ≤ squareCost (outcomes G o v p) C a u w := by
  have hc : Continuous (fun x => u x-w x) := cu.sub cw
  unfold meanTest squareCost
  rw [← ray_integral G o v h cu,← ray_integral G o v h hc]
  apply integrated_error (test_cont G o v p cu d) (test_cont G o v p cw d)
    (continuous_mass.comp (ray_cont G o v cu)) (continuous_mass.comp (ray_cont G o v hc))
  intro r
  have hh := quant_diff G o (ray G o v u r) h ha cd hd (ray G o v w r)
  rw [ray_sub] at hh
  exact hh

theorem score_diff {μ : Measure (Space X)} [IsFiniteMeasure μ] (ha : 0 < a)
    (cu : Continuous u) (cw : Continuous w) (cd : Continuous d) (hd : ∀ r, |d r| ≤ C) :
    |(∫ x, u x^2*d x ∂μ) - ∫ x, w x^2*d x ∂μ| ≤ squareCost μ C a u w := by
  apply integrated_error (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  intro x
  rw [mul_comm _ (d x),mul_comm (w x^2)]
  simpa only [sq_abs] using cost_scaled ha (le_refl |u x-w x|) (hd x)

def freeze (Y : Finset X) (r : Space X) (i : X) : Axis :=
  if i ∈ Y then ⟨(0,1),by simp⟩ else r i

omit [Fintype X] in
@[fun_prop] theorem freeze_cont (Y : Finset X) : Continuous (freeze Y) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ Y <;> simp only [freeze,h,ite_true,ite_false] <;> fun_prop

theorem freeze_depends (Y : Finset X) (u : Space X → ℝ) :
    DependsOn (fun x => u (freeze Y x)) (↑(Yᶜ) : Set X) := by
  intro x y he
  apply congrArg u
  funext i
  by_cases h : i ∈ Y
  · simp only [freeze,h,ite_true]
  simp only [freeze,h,ite_false,he i (Finset.mem_compl.mpr h)]

theorem unfreeze {Y : Finset X} (hp : Mixed.Uniform p) (hv : mass v = 1)
    (h : MeasurePreserving opposite (ref p) (ref p)) (ha : 0 < a)
    (cu : Continuous u) (cd : Continuous d) (hd : ∀ r, |d r| ≤ C) (hy : DependsOn d Y) :
    |(∫ r, u r^2*d r ∂outcomes G o v p) - meanTest G o v p u d| ≤
      2*squareCost (outcomes G o v p) C a u (fun x => u (freeze Y x)) := by
  let := prob_outcomes G o v hp hv
  have cw : Continuous (fun x => u (freeze Y x)) := cu.comp (freeze_cont _)
  have eq : meanTest G o v p (fun x => u (freeze Y x)) d =
      ∫ r, u (freeze Y r)^2*d r ∂outcomes G o v p :=
    tagged_real G o v h (freeze_depends Y u) hy disjoint_compl_left cw cd
  have hh := mean_diff G o v h ha cu cw cd hd
  rw [eq,abs_sub_comm] at hh
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (score_diff ha cu cw cd hd) hh)

end Readout
end Hubbard.Electron

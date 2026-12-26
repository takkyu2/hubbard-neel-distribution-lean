module

public import Hubbard.Mismatch
public import Hubbard.TrialForm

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

variable {κ : Type} [Fintype κ] {Z : κ → Finset X} {W : ℝ}

variable {G o} {t u e h K C : ℝ} {v : Ket X} {f : Space X → ℝ}
    {D : κ → Space X → ℝ} {I : Finset κ}

def costMass (μ : Measure (Space X)) (f : Space X → ℝ) := ∫ x, f x^2 ∂μ

def chosen (μ : Measure (Space X)) (f : Space X → ℝ) (I : Finset κ)
    (D : κ → Space X → ℝ) := ∑ z ∈ I, ∫ x, f x^2*D z x ∂μ

omit [Fintype X] in
theorem cost_total (μ : Measure (Space X)) (f : Space X → ℝ) (I : Finset κ)
    (Z : κ → Finset X) (hC : 0 ≤ C) (hh : 0 < h) :
    (∑ z ∈ I, 2*squareCost μ C h f (fun r => f (freeze (Z z) r))) ≤
      2*C*h*(I.card*costMass μ f) + 2*C*(h⁻¹+1)*(∑ z, mismatch μ f (Z z)) := by
  have hi : (∑ z ∈ I, mismatch μ f (Z z)) ≤ ∑ z, mismatch μ f (Z z) :=
    Finset.sum_le_univ_sum_of_nonneg (fun z => integral_nonneg (fun _ => sq_nonneg _))
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (by positivity)))
  unfold mismatch squareCost costMass
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

structure Supported (Z : κ → Finset X) (D : κ → Space X → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  localize : ∀ z, DependsOn (D z) (Z z)
  cont : ∀ z, Continuous (D z)
  bounded : ∀ z r, |D z r| ≤ C

theorem Supported.chosen_bound (hd : Supported Z D C) (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p)) (hv : Half o v) (hn : mass v = 1)
    (hh : 0 < h) (cf : Continuous f)
    (hx : Form G o p t u e h (I.card*h*K) (fun r => ∑ z ∈ I, D z r)) :
    let μ := outcomes G o v p
    |chosen μ f I D| ≤ (K+2*C)*h*(I.card*costMass μ f) +
      (∫ r, drift G o v t u e f r ∂base X p)/(t^2/u)/h +
      2*C*(h⁻¹+1)*(∑ z, mismatch μ f (Z z)) := by
  intro μ
  have hz : |chosen μ f I D - ∑ z ∈ I, meanTest G o v p f (D z)| ≤
      2*C*h*(I.card*costMass μ f) + 2*C*(h⁻¹+1)*(∑ z, mismatch μ f (Z z)) := by
    rw [chosen,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun z _ =>
        unfreeze G o v hp hn hm hh cf (hd.cont z) (hd.bounded z) (hd.localize z)).trans
        (cost_total μ f I Z hd.nonneg hh))
  have hy := hx.on_family hv cf hd.cont
  rw [ray_integral G o v hm cf] at hy
  have ht (x y : ℝ) : |x| ≤ |x-y|+|y| := by simpa using abs_sub_le x y 0
  refine (ht _ _).trans ((add_le_add hz hy).trans_eq ?_)
  unfold μ costMass
  ring

end Readout
end Hubbard.Electron

module

public import Hubbard.Outcomes

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)

def mx (d : Axis) : ℝ := 3/2 * nx d
def my (d : Axis) : ℝ := 3/2 * ny d

@[fun_prop] theorem cont_mx : Continuous mx := by unfold mx;fun_prop
@[fun_prop] theorem cont_my : Continuous my := by unfold my;fun_prop

theorem m_norm (d : Axis) : mx d ^ 2 + my d ^ 2 + mz d ^ 2 = 9/4 := by
  unfold mx my mz
  linarith only [unit d]

variable (hp : Mixed.Uniform p)
include hp

theorem xspin (i : X) : read G o p i (fun d => (mx d:ℂ)) = (G.sign i:ℂ) • sx o i := by
  simpa only [mx,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    using orient_x G o hp i

theorem yspin (i : X) : read G o p i (fun d => (my d:ℂ)) = (G.sign i:ℂ) • sy o i := by
  simpa only [my,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    using orient_y G o hp i

variable (ψ : Ket X) (m : Axis → ℝ) (hc : Continuous m) (A : X → Operator X)
    (hr : ∀ i, read G o p i (fun d => (m d:ℂ)) = A i)

include hc hr

theorem separate (i j : X) (hij : i ≠ j) :
    (∫ r, m (r i) * m (r j) ∂outcomes G o ψ p) = (ev ψ (A i * A j)).re := by
  rw [ex_real G o ψ p (by fun_prop)]
  simp only [Complex.ofReal_mul]
  rw [two G o hp (fun d => (m d:ℂ)) (fun d => (m d:ℂ)) (by fun_prop) (by fun_prop)
    i j hij,hr,hr]

theorem self (i : X) : (A i)ᴴ = A i := by
  rw [← hr,← one G o hp _ (by fun_prop),← quant_star G o p (by fun_prop)]
  simp

theorem self_square (i : X) : 0 ≤ (ev ψ (A i * A i)).re := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (A i)
  rw [self G o hp m hc A hr] at h
  exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg ψ)).1

variable (w : X → ℝ)

def projection (w : X → ℝ) (m : Axis → ℝ) (r : Space X) := ∑ i, w i * m (r i)

def observable (w : X → ℝ) (A : X → Operator X) := ∑ i, (w i:ℂ) • A i

omit hp hr in
@[fun_prop] theorem projection_cont : Continuous (projection w m) := by
  unfold projection;fun_prop

omit hp hr hc in
theorem expand_obs :
    (ev ψ (observable w A ^ 2)).re = ∑ i, ∑ j, w i * w j * (ev ψ (A i * A j)).re := by
  rw [observable,sq,Finset.sum_mul]
  simp only [Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ev_sum,Complex.re_sum,ev_smul,Complex.re_ofReal_mul,mul_assoc,mul_left_comm]

theorem second_identity (hn : mass ψ = 1) :
    (∫ r, projection w m r ^ 2 ∂outcomes G o ψ p) - (ev ψ (observable w A ^ 2)).re =
      ∑ i, w i ^ 2 * ((∫ r, m (r i) ^ 2 ∂outcomes G o ψ p) - (ev ψ (A i * A i)).re) := by
  have : IsProbabilityMeasure (outcomes G o ψ p) := prob_outcomes G o ψ hp hn
  have ex (r : Space X) : projection w m r ^ 2 =
      ∑ i, ∑ j, w i * w j * (m (r i) * m (r j)) := by
    simp only [projection,sq,Finset.sum_mul,Finset.mul_sum];apply Finset.sum_congr rfl
    intro i _;apply Finset.sum_congr rfl;intro j _;ring
  simp_rw [ex]
  rw [integral_finsetSum _ (fun i _ => Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (.of_compactSpace _)),expand_obs,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (.of_compactSpace _)),← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [integral_const_mul,← sq,mul_sub];simp only [sq]
  · intro j _ hji
    rw [integral_const_mul,separate G o hp ψ m hc A hr i j hji.symm,sub_self]
  · simp

end Readout
end Hubbard.Electron

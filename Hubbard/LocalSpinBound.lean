module

public import Hubbard.RadialRead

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

variable (ψ : Ket X) (hn : mass ψ = 1)

include hn in
theorem pauli (A : Operator X)
    (h₁ : (1+(2:ℂ) • A).PosSemidef) (h₂ : (1-(2:ℂ) • A).PosSemidef) :
    (ev ψ (A*A)).re ≤ 1/4 := by
  have hc : Commute (1 + (2:ℂ) • A) (1 - (2:ℂ) • A) :=
    (Commute.one_left _).add_left ((Commute.one_right _).sub_right (Commute.refl _))
  have h := hc.mul_nonneg h₁.nonneg h₂.nonneg
  have he : (1 + (2:ℂ) • A)*(1 - (2:ℂ) • A) = 1 - (4:ℂ) • (A*A) := by
    simp only [add_mul,mul_sub,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul];module
  rw [he] at h
  have hv : 0 ≤ ev ψ (1 - (4:ℂ) • (A*A)) :=
    (Matrix.nonneg_iff_posSemidef.mp h).dotProduct_mulVec_nonneg ψ
  rw [ev_sub,ev_one,ev_smul,hn] at hv
  have h' := (Complex.nonneg_iff.mp hv).1
  norm_num at h'
  linarith

def opposite (d : Axis) : Axis :=
  ⟨(-d.val.1,-d.val.2),by simpa using d.property⟩

theorem antipodal (d : Axis) (i : X) : spin o i (opposite d) = -spin o i d := by
  simp only [opposite,spin,nx,ny,nz,Complex.neg_re,Complex.neg_im,Complex.ofReal_neg,neg_smul]
  abel

include hn

theorem estimate_spin (d : Axis) (i : X) :
    (ev ψ (signed G (fun j => spin o j d) i * signed G (fun j => spin o j d) i)).re ≤ 1/4 := by
  apply pauli ψ hn
  · simpa only [localOp,signed,smul_smul] using local_positive G o i d
  simpa only [localOp,antipodal,smul_neg,signed,smul_smul,sub_eq_add_neg] using
    local_positive G o i (opposite d)

theorem upper_local (i : X) : localSq G o ψ i ≤ 3/4 := by
  have hx := estimate_spin G o ψ hn ⟨(1,0),by simp⟩ i
  have hy := estimate_spin G o ψ hn ⟨(Complex.I,0),by simp⟩ i
  have hz := estimate_spin G o ψ hn ⟨(0,1),by simp⟩ i
  unfold localSq
  simp [spin,nx,ny,nz,signed] at hx hy hz ⊢
  linarith only [hx,hy,hz]

variable (hp : Mixed.Uniform p)
include hp

theorem error_interval (w : X → ℝ) :
    (∫ r, radiusSq w r ∂outcomes G o ψ p) - (ev ψ (observedSq G o w)).re ∈
      Set.Icc (3/2 * ∑ i, w i ^ 2) (9/4 * ∑ i, w i ^ 2) := by
  rw [radial G o w hp ψ hn,Finset.mul_sum,Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (3/2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [upper_local G o ψ hn i]) (sq_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm (9/4:ℝ)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (onsite G o hp ψ i)) (sq_nonneg _)

end Readout
end Hubbard.Electron

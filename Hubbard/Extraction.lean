module

public import Hubbard.TableBound
public import Hubbard.TransportDisk
public import Hubbard.Pressure

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]

variable (G : Lattice X) (t u e τ : ℝ) (d : ℕ)

theorem charge_real (P : Operator X) :
    charge G t u e τ d P =
      exp ((d*τ) • generator G t u e) * P * exp (-((d*τ) • generator G t u e)) := by
  have h : (d:ℂ)*τ = ((d*τ:ℝ):ℂ) := by simp
  rw [charge,Motion.U,Motion.U,neg_smul,h,Complex.coe_smul]

theorem charged_sum (P : I → Operator X) (h : ℝ) :
    ∑ i, ((h:ℂ)*Complex.I) • charge G t u e τ d (P i) =
      exp ((d*τ) • generator G t u e) * (h • (Complex.I • ∑ i, P i)) *
        exp (-((d*τ) • generator G t u e)) := by
  simp only [charge_real,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,
    mul_smul_comm,smul_mul_assoc,mul_smul,Complex.coe_smul]

theorem reduce_clock (A : Operator X) (hm : m = 2*d) :
    Flow.U (-A) (m*τ) = exp (-((d*τ) • A + (d*τ) • A)) := by
  rw [Flow.U,← add_smul,smul_neg,hm]
  push_cast
  rw [two_mul,add_mul]

theorem main_order {P : I → Operator X} {h w : ℝ} (hm : m = 2*d)
    (hg : (generator G t u e).PosSemidef)
    (hp : IsSelfAdjoint (Complex.I • ∑ i, P i))
    (hb : ‖Flow.U (-generator G t u e) (m*τ) *
      exp (∑ i, ((h:ℂ)*Complex.I) • charge G t u e τ d (P i))‖ ≤ Real.exp w) :
    h • (Complex.I • ∑ i, P i) ≤ w • (1 : Operator X) + (m*τ) • generator G t u e := by
  have hg' := Matrix.isHermitian_iff_isSelfAdjoint.mp hg.isHermitian
  rw [charged_sum,reduce_clock τ d _ hm] at hb
  have ho := Pressure.order (A:=Operator X) (H:=(d*τ) • generator G t u e)
    (B:=h • (Complex.I • ∑ i, P i)) (IsSelfAdjoint.smul (IsSelfAdjoint.all (d*τ)) hg')
    (IsSelfAdjoint.smul (IsSelfAdjoint.all h) hp) hb
  rw [Algebra.algebraMap_eq_smul_one,← add_smul,← add_mul,← two_mul] at ho
  rw [hm,Nat.cast_mul,Nat.cast_ofNat]
  exact ho

theorem charge_time (P : Operator X) :
    charge G t u e τ d P = Flow.U (-generator G t u e) (-(d*τ)) *
      P * Flow.U (-generator G t u e) (d*τ) := by
  simp only [charge_real,Flow.U,smul_neg,neg_smul,neg_neg]

theorem error_transport {P Q : Operator X} {F : Test X m} {Ω : Set X} (hm : m = 2*d)
    (hf : F.Local Ω)
    (ho : F.output G t u e τ = Test.frame (-generator G t u e) (d*τ) Q) :
    error G t u e τ d P F 1 =
      Motion.transport (-generator G t u e) (↑(d*τ:ℝ)) (P-Q) := by
  have hh := first_error G t u e τ d P F hf
  rw [charge_time,ho,Test.frame] at hh
  let A := -generator G t u e
  let s : ℝ := d*τ
  have hm' : (m:ℝ)*τ = s+s := by rw [hm]; push_cast; unfold s; ring
  have hp : Flow.U A (m*τ) * Flow.U A (-s) = Flow.U A s := by
    rw [← U_add,hm',add_neg_cancel_right]
  have hy : Flow.U A s * Flow.U A (-(m*τ)) = Flow.U A (-s) := by
    rw [← U_add,hm',show s+ -(s+s) = -s by ring]
  have hi := congrArg (fun B => B * Flow.U A (-(m*τ))) hh
  change error G t u e τ d P F 1 * Flow.U A (m*τ) * Flow.U A (-(m*τ)) =
      (Flow.U A (m*τ) * (Flow.U A (-s) * P * Flow.U A s) -
      Flow.U A s * Q * Flow.U A s) * Flow.U A (-(m*τ)) at hi
  rw [mul_assoc,← U_add,add_neg_cancel,Flow.zero,mul_one,
    ← mul_assoc,← mul_assoc,hp,sub_mul,mul_assoc _ (Flow.U A s),hy,
    mul_assoc _ (Flow.U A s),hy] at hi
  rw [Motion.transport,U_real,← Complex.ofReal_neg,U_real,mul_sub,sub_mul]
  exact hi

end Cube
end Record
end Hubbard.Electron

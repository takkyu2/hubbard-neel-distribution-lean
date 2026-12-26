module

public import Hubbard.TwoLeg
public import Hubbard.CrossVariation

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

variable {J : Type} [Fintype J] {a : ℝ} {T S : J → Op X}

theorem coupled_bound (ht : ‖plain T‖ ≤ a) (hs : ‖plain S‖ ≤ a)
    {w : J → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖coupled T S w‖ ≤ a := by
  apply op_contract ((norm_nonneg _).trans ht)
  intro φ ψ
  rw [coupled_inner]
  have hb := cross_variation (through_plain ht) (through_plain hs) (coeff φ) (coeff ψ)
  rw [hs_mass,hs_mass] at hb
  refine le_trans (b := 2 * ∑ j, ‖((coeff φ)ᴴ * (T j * coeff ψ * (S j)ᴴ)).trace‖) ?_ hb
  gcongr
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw j)

variable {H : Type} [Fintype H]

def chain (T : J → Op X) (U : H → Op X) : J × H → Op X :=
  fun j => T j.1 * U j.2

theorem plain_chain (T : J → Op X) (U : H → Op X) :
    plain (chain T U) = plain T * plain U := by
  simp only [plain_eq,chain,cp_mul,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem coupled_chain (T S : J → Op X) (U V : H → Op X) (w : J → ℂ) (z : H → ℂ) :
    coupled (chain T U) (chain S V) (fun j => w j.1 * z j.2) =
      coupled T S w * coupled U V z := by
  simp only [coupled,chain,twoLeg_mul,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul,smul_smul]
  simp only [mul_comm (z _) (w _)]
  rw [Finset.sum_comm]

end Record
end Hubbard.Electron

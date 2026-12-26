module

public import Hubbard.EntryCost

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
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}

theorem leg_up (i : X) (b : Bool) :
    twoLeg (c (order X) i b) 1 = c (spinOrder X) (i,true) b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [twoLeg_apply,coeff_up,Matrix.conjTranspose_one,mul_one]

theorem leg_down (i : X) (b : Bool) :
    twoLeg (Matrix.diagonal Electron.parity) (c (order X) i b) =
      c (spinOrder X) (i,false) b := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [twoLeg_apply,coeff_dn,c_adj,c_transpose,mul_assoc]

theorem leg_flip (i : X) :
    twoLeg (c (order X) i true + c (order X) i false) 1 = flipOne (spinOrder X) i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [twoLeg_apply,flipOne,Matrix.add_mulVec,coeff_add,coeff_up,coeff_up,add_mul,
    Matrix.conjTranspose_one,mul_one]

theorem Entry.flip (Λ : Lattice X) (i : X) : Entry Λ (flipOne (spinOrder X) i) 1 := by
  refine .of_pair (cp_gate (majorana_gate (order X) i)) (S:=1) ?_ ?_
  · rw [cp_one,norm_one]
  · rw [leg_flip,flipOne,act_add,shiba_up,shiba_up]

theorem Entry.letter (Λ : Lattice X) (i : X) (s b : Bool) :
    Entry Λ (c (spinOrder X) (i,s) b) 1 := by
  cases s
  · have hπ : IsGate (Matrix.diagonal Electron.parity : Op X) :=
      (show Fermion.Signs (fun _ : X => -1) by intro; norm_num).gate
    have hd : Entry Λ ((Λ.sign i:ℂ) • c (spinOrder X) (i,false) b) 1 := by
      refine .of_pair (cp_gate hπ) (cp_letter (order X) i (!b)) ?_
      rw [leg_down,shiba_dn,Bool.not_not]
    have hs : (Λ.sign i:ℂ) * (Λ.sign i:ℂ) = 1 := by
      rw [← Complex.ofReal_mul,Λ.unit,Complex.ofReal_one]
    have hn : ‖(Λ.sign i:ℂ)‖ = 1 := by
      rcases mul_self_eq_one_iff.mp hs with h|h <;> simp [h]
    simpa only [smul_smul,hs,one_smul,hn,one_mul] using hd.smul (Λ.sign i:ℂ)
  · refine .of_pair (cp_letter (order X) i b) (S:=1) ?_ ?_
    · rw [cp_one,norm_one]
    · rw [leg_up,shiba_up]

theorem Entry.bilinear (Λ : Lattice X) (i : X) (s : Bool) (j : X) (b : Bool) :
    Entry Λ (Electron.bilinear (spinOrder X) i s j b) 1 :=
  (Entry.letter Λ i s true).prod (Entry.letter Λ j b false)

end Branch
end Record
end Hubbard.Electron

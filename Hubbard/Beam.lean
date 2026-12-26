module

public import Hubbard.Bending
public import Hubbard.LocalDeletion
public import Hubbard.OnsiteTurn

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Charge Electron.Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
variable (Λ : Electron.Lattice M) {i j k : M} {F G : Operator M} {r u : ℝ}

def Xsite (i : M) := (Λ.sign i:ℂ) • (turn ω i true + turn ω i false)
def Zsite (i : M) := n ω i true - n ω i false

theorem Xeq (i : M) : Xsite Λ i = (Λ.sign i:ℂ) • (plus ω i + minus ω i) := rfl

theorem Zeq (i : M) : Zsite i = (2:ℂ) • sz ω i := by rw [Zsite,sz,smul_smul];norm_num

theorem Zsingle (i : M) : Zsite i = Record.single ω i true - Record.single ω i false := by
  rw [Zsite,Record.single,Record.single,Bool.not_true,Bool.not_false,mul_sub,mul_sub,
    mul_one,mul_one,n_commute ω i i false true]
  abel

theorem Xadj (i : M) : (Xsite Λ i)ᴴ = Xsite Λ i := by
  simp only [Xsite,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.conjTranspose_add,Charge.turn_adj,Bool.not_true,Bool.not_false,add_comm]

theorem Zadj (i : M) : (Zsite i)ᴴ = Zsite i := by
  rw [Zsite,Matrix.conjTranspose_sub,n_adj,n_adj]

theorem Xsq (i : M) : Xsite Λ i * Xsite Λ i = good i := by
  rw [Xsite,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,
    Λ.unit,Complex.ofReal_one,one_smul,add_mul,mul_add,mul_add,turn_nil,turn_nil,
    zero_add,add_zero,split_good ω]
  exact congrArg₂ (·+·) (turn_restore ω i true) (turn_restore ω i false)

theorem Zsq (i : M) : Zsite i * Zsite i = good i := by
  rw [Zsingle,split_good ω]
  simp [sub_mul,mul_sub,proj_table]

theorem anticommute (i : M) : Xsite Λ i * Zsite i = -(Zsite i * Xsite Λ i) := by
  rw [Xsite,Zsingle,Matrix.smul_mul,Matrix.mul_smul,← smul_neg]
  simp only [mul_sub,sub_mul,add_mul,mul_add,proj_turn,turn_proj,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
  simp [sub_eq_add_neg,add_comm]

theorem Xgood (i : M) : Xsite Λ i * good i = Xsite Λ i := by
  rw [Xsite,Matrix.smul_mul,add_mul,(turn_on ..).2,(turn_on ..).2]

theorem goodX (i : M) : good i * Xsite Λ i = Xsite Λ i := by
  rw [← Xsq Λ i,mul_assoc,Xsq,Xgood]

theorem Zgood (i : M) : Zsite i * good i = Zsite i := by
  rw [Zsingle,split_good ω];simp [mul_add,add_mul,proj_table,sub_eq_add_neg]

theorem goodZ (i : M) : good i * Zsite i = Zsite i := by
  rw [← Zsq i,mul_assoc,Zsq,Zgood]

def beam (i : M) := (1/2:ℂ) • (good i + Xsite Λ i)

theorem beam_adj (i : M) : (beam Λ i)ᴴ = beam Λ i := by
  simp [beam,good_adj,Xadj]

theorem beam_good (i : M) : beam Λ i * good i = beam Λ i := by
  rw [beam,Matrix.smul_mul,add_mul,good_sq,Xgood]

theorem good_beam (i : M) : good i * beam Λ i = beam Λ i := by
  rw [beam,Matrix.mul_smul,mul_add,good_sq,goodX]

theorem beam_X (i : M) : beam Λ i * Xsite Λ i = beam Λ i := by
  rw [beam,Matrix.smul_mul,add_mul,goodX,Xsq,add_comm]

theorem beam_sq (i : M) : beam Λ i * beam Λ i = beam Λ i := by
  calc
    _ = (1/2:ℂ) • (beam Λ i + beam Λ i) := by
      conv_lhs => rhs;unfold beam
      rw [Matrix.mul_smul,mul_add,beam_good,beam_X]
    _ = _ := by module

theorem beam_Z (i : M) : beam Λ i * Zsite i * beam Λ i = 0 := by
  conv_lhs => rhs; unfold beam
  rw [Matrix.mul_smul,mul_add,mul_assoc,Zgood,mul_assoc,← neg_eq_iff_eq_neg.mpr (anticommute Λ i),
    mul_neg,← mul_assoc,beam_X,add_neg_cancel,smul_zero]

theorem beam_pair (i : M) : beam Λ i + Zsite i * beam Λ i * Zsite i = good i := by
  rw [beam,Matrix.mul_smul,Matrix.smul_mul,mul_add,Zgood,add_mul,Zsq,
    ← neg_eq_iff_eq_neg.mpr (anticommute Λ i),neg_mul,mul_assoc,Zsq,Xgood]
  module

end Transverse
end Hubbard

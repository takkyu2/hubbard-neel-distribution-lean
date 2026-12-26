module

public import Hubbard.Exchange
public import Hubbard.Irreducible
public import Hubbard.Center

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Current
variable (G : Lattice X) (o : Ordering X)

def Z (i : X) := n o i true - n o i false
def strand (i j : X) (s : Bool) := bilinear o i s j s
def sumSpin (i j : X) := strand o i j true + strand o i j false
def route (i j : X) (z : ℂ) := sumSpin o i j + z • sumSpin o j i
def twist (i j : X) := plus o i * minus o j - plus o j * minus o i

theorem bond_eq (i j : X) : ∑ s, link o i j s = route o i j 1 := by
  rw [Fintype.sum_bool]
  simp only [route,sumSpin,strand,link,one_smul]
  abel

theorem Z_eq (i : X) : Z o i = (2:ℂ) • sz o i := by
  rw [sz,smul_smul,show (2:ℂ)*(1/2)=1 by norm_num,one_smul]
  rfl

theorem left_sub (A B C : Operator X) : bracket (A - B) C = bracket A C - bracket B C := by
  unfold bracket
  noncomm_ring

theorem left_add (A B C : Operator X) : bracket (A + B) C = bracket A C + bracket B C := by
  unfold bracket
  noncomm_ring

theorem left_smul (A B : Operator X) (z : ℂ) : bracket (z • A) B = z • bracket A B := by
  simp [bracket,smul_sub]

theorem Z_strand (i k l : X) (s : Bool) :
    bracket (Z o i) (strand o k l s) = ((if s then (1:ℂ) else -1) *
      ((if i=k then 1 else 0) - (if i=l then 1 else 0))) • strand o k l s := by
  have he (u : Bool) :
      bracket (n o i u) (strand o k l s) =
        (if i=k ∧ u=s then strand o k l s else 0) - (if i=l ∧ u=s then strand o k l s else 0) := by
    simp only [n,strand,bilinear,create,destroy,bracket_E_E,Prod.mk.injEq]
    split_ifs <;> grind
  rw [Z,left_sub,he,he]
  cases s <;> simp [sub_smul,ite_smul]

theorem double_Z {i j : X} (h : i ≠ j) (k l : X) (s : Bool) :
    bracket (Z o i) (bracket (Z o j) (strand o k l s)) =
      -(hits i j k l:ℂ) • strand o k l s := by
  rw [Z_strand,bracket_smul,Z_strand,smul_smul]
  congr 1
  unfold hits
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one]
  grind

theorem double_bond {i j : X} (h : i ≠ j) (k l : X) :
    bracket (Z o i) (bracket (Z o j) (route o k l 1)) =
      -(hits i j k l:ℂ) • route o i j 1 := by
  have hf : hits i j l k = hits i j k l := by simp only [hits,or_comm]
  simp only [route,one_smul,sumSpin,bracket_add,double_Z o h,hf,← smul_add]
  unfold hits
  split
  · rename_i hp
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [add_comm]
  simp

theorem Z_n (i k : X) (s : Bool) : bracket (Z o i) (n o k s) = 0 := by
  change bracket _ (strand _ _ _ _) = _
  rw [Z_strand,sub_self,mul_zero,zero_smul]

theorem Z_one (i : X) : bracket (Z o i) 1 = 0 := by simp [bracket]

theorem Z_hop {i j : X} (h : i ≠ j) :
    bracket (Z o i) (bracket (Z o j) (hopping G o)) =
      -(multiplicity G i j:ℂ) • route o i j 1 := by
  simp only [hopping,bond_eq,bracket_sum,double_bond o h,multiplicity,
    Complex.ofReal_sum,← Finset.sum_smul,Finset.sum_neg_distrib]

def shifted (t u e : ℝ) := centered G o t u - (e:ℂ) • 1

/-- Equation (4.15) with the multiplicity of an undirected edge. -/
theorem detect (t u e : ℝ) {i j : X} (h : i ≠ j) :
    bracket (Z o i) (bracket (shifted G o t u e) (Z o j)) =
      (-(t:ℂ) * multiplicity G i j) • route o i j 1 := by
  have he (A B : Operator X) : bracket A B = (-1:ℂ) • bracket B A := by
    rw [neg_one_smul,bracket,bracket,neg_sub]
  rw [he (shifted G o t u e)]
  simp only [shifted,centered,H,doublons,N,bracket_sub,bracket_add,bracket_smul,bracket_sum,
    bracket_mul,Z_n,Z_one,mul_zero,zero_mul,Finset.sum_const_zero,smul_zero,
    sub_zero,add_zero,Z_hop G o h,smul_smul]
  module

theorem sum_brack (i j k l : X) :
    bracket (sumSpin o i j) (sumSpin o k l) =
      (if j=k then sumSpin o i l else 0) - (if i=l then sumSpin o k j else 0) := by
  simp only [sumSpin,strand,bilinear,create,destroy,bracket_add,left_add,bracket_E_E,
    Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,and_false,and_true,ite_false,
    sub_self,add_zero,zero_add]
  rw [sub_add_sub_comm]
  congr 1 <;> split <;> simp

theorem extend {i j k : X} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z w : ℂ) :
    bracket (route o i j z) (route o j k w) = route o i k (-(z*w)) := by
  simp only [route,bracket_add,left_add,left_smul,bracket_smul,sum_brack,hij,hjk,hik,
    ite_true,ite_false,add_zero,zero_add,sub_zero,
    zero_sub,smul_zero,smul_smul]
  module

theorem square_strand {i j : X} (h : i ≠ j) (s : Bool) :
    strand o i j s * strand o i j s = 0 := by
  rw [strand,Exchange.double_cross o h]
  simp only [create,c_nil,zero_mul]

def halfRoute (i j : X) (s : Bool) (z : ℂ) :=
  strand o i j s + z • strand o j i (!s)

theorem split_route (i j : X) (z : ℂ) :
    route o i j z = halfRoute o i j true z + halfRoute o i j false z := by
  simp only [route,sumSpin,halfRoute,Bool.not_true,Bool.not_false,smul_add]
  abel

theorem half_sq {i j : X} (h : i ≠ j) (s : Bool) (z : ℂ) :
    (halfRoute o i j s z)^2 = (-2*z) •
      (if s then plus o i * minus o j else plus o j * minus o i) := by
  rw [sq,halfRoute,add_mul,mul_add,mul_add,square_strand o h,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,square_strand o h.symm]
  simp only [smul_zero,add_zero,zero_add,strand,Exchange.cross o h,Exchange.cross o h.symm]
  cases s <;>
    simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,
      ite_true,zero_sub,← plus.eq_def,← minus.eq_def,Exchange.plus_comm o h,Exchange.plus_comm o h.symm] <;>
    module

theorem Z_route {i j : X} (h : i ≠ j) (z : ℂ) :
    bracket (Z o i) (route o i j z) =
      halfRoute o i j true z - halfRoute o i j false z := by
  simp [route,sumSpin,halfRoute,bracket_add,bracket_smul,Z_strand,h]
  abel

/-- Alternative to resolving the two opposite single occupations in
(4.16). A third density commutator extracts their antisymmetric difference. -/
theorem extract {i j : X} (h : i ≠ j) (z : ℂ) :
    bracket (Z o i) (route o i j z ^ 2) = (-4*z) • twist o i j := by
  have he (P Q : Operator X) :
      (P-Q)*(P+Q)+(P+Q)*(P-Q) = P^2+P^2-(Q^2+Q^2) := by noncomm_ring
  rw [sq,bracket_mul,Z_route o h,split_route,he,half_sq o h,half_sq o h]
  simp only [twist,ite_true,Bool.false_eq_true,ite_false]
  module

theorem twist_adj (i j : X) : (twist o i j)ᴴ = - twist o i j := by
  rw [twist,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    adj_plus,adj_plus,adj_minus,adj_minus,neg_sub]

theorem Z_off {i k l : X} (h : i ≠ k) (g : i ≠ l) (s r : Bool) :
    bracket (Z o i) (bilinear o k s l r) = 0 := by
  simp [Z,n,bilinear,create,destroy,left_sub,bracket_E_E,h,g]

theorem twist_off {i j k : X} (h : k ≠ i) (g : k ≠ j) :
    bracket (Z o k) (twist o i j) = 0 := by
  simp only [twist,plus,minus,bracket_sub,bracket_mul,Z_off o h h,Z_off o g g,
    zero_mul,mul_zero,zero_add,sub_self]

end Current
end Hubbard.Electron

module

public import Hubbard.Single

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

theorem cross {i j : X} (h : i ≠ j) (s t : Bool) :
    bilinear o i s j s * bilinear o j t i t =
      (if s = t then n o i s else 0) - bilinear o i s i t * bilinear o j t j s := by
  have he (a b c d : Operator X) :
      a*b*(c*d) + a*d*(c*b) = a*(b*c+c*b)*d + a*(d*c+c*d)*b - a*c*(b*d+d*b) := by
    noncomm_ring
  rw [eq_sub_iff_add_eq]
  simp only [bilinear,create,destroy,he,car]
  by_cases e : s = t
  · subst t
    simp [h,n,bilinear,create,destroy]
  simp [e,h]

theorem double_cross {i j : X} (h : i ≠ j) (s t : Bool) :
    bilinear o i s j s * bilinear o i t j t =
      (create o i s * create o i t) * (destroy o j t * destroy o j s) := by
  have he (a b c d : Operator X) :
      a*b*(c*d) = a*c*(d*b) + a*(b*c+c*b)*d - a*c*(b*d+d*b) := by
    noncomm_ring
  simp only [bilinear,create,destroy]
  rw [he,car,car]
  simp [h.symm]

theorem delta_kill (j : X) (s t : Bool) :
    destroy o j t * destroy o j s * good j = 0 := by
  by_cases h : s = t
  · subst t
    rw [destroy,c_nil,zero_mul]
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  funext σ
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,destroy,destroy,c_action,c_action,good_action]
  cases s <;> cases t <;> simp [defect]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

theorem double_zero {i j : X} (h : i ≠ j) (s t : Bool) :
    bilinear o i s j s * bilinear o i t j t * active i j = 0 := by
  rw [double_cross o h,active_swap,active,← mul_assoc,mul_assoc _ (destroy o j t * _),
    delta_kill,mul_zero,zero_mul]

theorem cross_sum {i j : X} (h : i ≠ j) (s t : Bool) :
    link o i j s * link o i j t * active i j =
      ((if s = t then n o i s else 0) - bilinear o i s i t * bilinear o j t j s +
       ((if s = t then n o j s else 0) - bilinear o j s j t * bilinear o i t i s)) *
       active i j := by
  have he : bilinear o j s i s * bilinear o j t i t * active i j = 0 := by
    rw [active_swap,double_zero o h.symm]
  rw [link,link,add_mul,mul_add,mul_add,add_mul,add_mul,add_mul,double_zero o h,
    he,cross o h,cross o h.symm]
  simp [add_mul]

def diagonal (i j : X) : Operator X :=
  n o i true + n o j true - n o i true * n o j true - n o j true * n o i true

theorem same_spin {i j : X} (h : i ≠ j) (s : Bool) :
    link o i j s * link o i j s * active i j = diagonal o i j * active i j := by
  rw [cross_sum o h,ite_eq_left rfl,ite_eq_left rfl]
  change (n o i s - n o i s * n o j s + (n o j s - n o j s * n o i s)) *
    active i j = _
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [diagonal,active,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,Pi.add_apply,
    Pi.sub_apply,good_action,n_eq,number_action,defect]
  cases s <;> cases σ (i,true) <;> cases σ (j,true) <;> cases σ (i,false) <;>
    cases σ (j,false) <;> simp

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

theorem adj_delta_kill (i : X) : (Delta o i)ᴴ * good i = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  funext σ
  rw [Delta,Matrix.conjTranspose_mul,destroy_adj,destroy_adj,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,create,create,c_action,c_action,good_action]
  simp [defect]

theorem plus_comm {i j : X} (h : i ≠ j) :
    minus o j * plus o i = plus o i * minus o j := by
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp [minus,plus,bilinear,create,destroy,bracket_E_E,h.symm]

variable (G : Lattice X)

def flipHop (i j : X) := liftPlus G o i * (liftPlus G o j)ᴴ

def effective (i j : X) :=
  diagonal o i j - (flipHop o G i j + flipHop o G j i)

theorem flip_active {i j : X} (h : i ≠ j) :
    flipHop o G i j * active i j = plus o i * minus o j * active i j := by
  have hl : liftPlus G o i * good i = plus o i * good i := by
    rw [liftPlus,add_mul,Matrix.smul_mul,adj_delta_kill,smul_zero,add_zero]
  have hr : (liftPlus G o j)ᴴ * good j = minus o j * good j := by
    rw [liftPlus,Matrix.conjTranspose_add,adj_plus,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose,add_mul,Matrix.smul_mul,Delta,delta_kill,
      smul_zero,add_zero]
  have hm : Commute (good i) (minus o j) :=
    (Commute.one_left _).sub_left (bad_bil_away o h h _ _)
  have hi : liftPlus G o i * minus o j * good i = plus o i * minus o j * good i := by
    rw [mul_assoc,← hm.eq,← mul_assoc,hl,mul_assoc,hm.eq,mul_assoc]
  rw [flipHop,active_swap,active,← mul_assoc,mul_assoc (liftPlus _ _ _),hr,← mul_assoc,
    mul_assoc _ (good j) (good i),(good_comm j i).eq,← mul_assoc,hi,mul_assoc]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable (G : Lattice X)

theorem transfer_sq {i j : X} (h : i ≠ j) :
    transfer o i j * transfer o i j * active i j =
      (effective o G i j + effective o G i j) * active i j := by
  rw [transfer,Fintype.sum_bool,add_mul,mul_add,mul_add,add_mul,add_mul,add_mul,
    same_spin o h,same_spin o h,cross_sum o h true false,cross_sum o h false true]
  have he : flipHop o G j i * active i j = plus o j * minus o i * active i j := by
    rw [active_swap,flip_active o G h.symm]
  simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,zero_sub]
  change diagonal o i j * active i j +
      ((-(plus o i * minus o j) + (-(plus o j * minus o i))) * active i j) +
    ((-(minus o i * plus o j) + (-(minus o j * plus o i))) * active i j +
      diagonal o i j * active i j) = _
  simp only [effective,add_mul,sub_mul,flip_active o G h,he,plus_comm o h,plus_comm o h.symm,
    neg_mul]
  abel

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable (G : Lattice X)

theorem norm_n (i : X) (s : Bool) : ‖n o i s‖ ≤ 1 :=
  Bound.bil o i s i s

theorem norm_plus (i : X) : ‖liftPlus G o i‖ ≤ 1 := by
  have hh := norm_n o i true
  rw [← lift_occ G] at hh
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (liftPlus G o i)ᴴ
  rw [Matrix.conjTranspose_conjTranspose,Matrix.l2_opNorm_conjTranspose] at he
  rw [he] at hh
  nlinarith

theorem norm_flip (i j : X) : ‖flipHop o G i j‖ ≤ 1 :=
  (Bound.mul (norm_plus o G i)
    ((Matrix.l2_opNorm_conjTranspose _).trans_le (norm_plus o G j))).trans_eq (mul_one _)

theorem norm_diag (i j : X) : ‖diagonal o i j‖ ≤ 4 := by
  have hi := norm_n o i true
  have hj := norm_n o j true
  exact (Bound.sub (Bound.sub (Bound.add hi hj) (Bound.mul hi hj)) (Bound.mul hj hi)).trans_eq
    (by norm_num)

theorem norm_effective (i j : X) : ‖effective o G i j‖ ≤ 6 :=
  (Bound.sub (norm_diag o i j) (Bound.add (norm_flip o G i j) (norm_flip o G j i))).trans_eq
    (by norm_num)

theorem make_sq {i j : X} (h : i ≠ j) :
    (make o i j)ᴴ * make o i j =
      active i j * (effective o G i j + effective o G i j) * active i j := by
  rw [make_adj,make,mul_assoc,← mul_assoc (transfer _ _ _),transfer_sq o G h,mul_assoc]

end Exchange
end Hubbard.Electron

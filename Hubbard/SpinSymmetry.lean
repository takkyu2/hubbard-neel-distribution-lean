module

public import Hubbard.Sector

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable (G : Lattice X) (o : Ordering X)

theorem N_comm (s t : Bool) : Commute (N o s) (N o t) := by
  change N o s * N o t = N o t * N o s
  rw [N,N,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => n_commute ..

theorem N_bracket (s : Bool) (i j : X) (a b : Bool) :
    bracket (N o s) (bilinear o i a j b) =
      (if s = a then bilinear o i a j b else 0) - (if s = b then bilinear o i a j b else 0) := by
  simp only [N,n,bilinear,create,destroy,sum_bracket,bracket_E_E,Prod.mk.injEq,
    Finset.sum_sub_distrib]
  cases s <;> cases a <;> cases b <;> simp

theorem N_H (s : Bool) (t U : ℝ) : Commute (N o s) (H G o t U) := by
  apply sub_eq_zero.mp
  change bracket _ _ = _
  have hz (i j : X) (a : Bool) : bracket (N o s) (bilinear o i a j a) = 0 := by
    rw [N_bracket,sub_self]
  simp only [H,hopping,link,doublons,n,bracket_add,bracket_smul,bracket_sum,bracket_mul,
    hz,zero_mul,mul_zero,zero_add,Finset.sum_const_zero,smul_zero]

theorem H_total (t U : ℝ) : Commute (H G o t U) (N o true + N o false) :=
  ((N_H G o true t U).add_left (N_H G o false t U)).symm

theorem plus_doublon (i : X) : bracket (TotalPlus o) (n o i true * n o i false) = 0 := by
  have he (j : Mode X) : c o j true * c o j false * c o j true = c o j true := by
    have ha : c o j false * c o j true = 1 - c o j true * c o j false :=
      eq_sub_of_add_eq ((car o j j false true).trans (by simp))
    rw [mul_assoc,ha,mul_sub,mul_one,← mul_assoc,c_nil,zero_mul,sub_zero]
  have hf (j : Mode X) : c o j false * c o j true * c o j false = c o j false := by
    have ha : c o j true * c o j false = 1 - c o j false * c o j true :=
      eq_sub_of_add_eq ((car o j j true false).trans (by simp))
    rw [mul_assoc,ha,mul_sub,mul_one,← mul_assoc,c_nil,zero_mul,sub_zero]
  simp only [n,bracket_mul,comm_plus,ite_true,Bool.false_eq_true,ite_false,zero_sub,sub_zero]
  simp only [bilinear,create,destroy,neg_mul]
  rw [← mul_assoc _ (c o (i,true) true) (c o (i,false) false),he,
    mul_assoc _ (c o (i,false) false),← mul_assoc (c o (i,false) false),hf,neg_add_cancel]

theorem plus_H (t U : ℝ) : Commute (TotalPlus o) (H G o t U) := by
  have he (i j : X) : bracket (TotalPlus o) (∑ s, link o i j s) = 0 := by
    simp only [Fintype.sum_bool,link,bracket_add,comm_plus,ite_true,
      Bool.false_eq_true,ite_false,sub_zero,zero_sub]
    abel
  apply sub_eq_zero.mp
  change bracket _ _ = _
  rw [H,bracket_add,bracket_smul,bracket_smul,doublons,hopping,bracket_sum,bracket_sum]
  simp_rw [plus_doublon]
  have hf (i) : bracket (TotalPlus o) (∑ a, ∑ s, link o i (G.next i a) s) = 0 := by
    rw [bracket_sum]; simp only [he,Finset.sum_const_zero]
  simp only [hf,Finset.sum_const_zero,smul_zero,zero_add]

theorem minus_H (t U : ℝ) : Commute (TotalMinus o) (H G o t U) := by
  have h := congrArg Matrix.conjTranspose (plus_H G o t U).eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,H_adj,adj_TotalPlus] at h
  exact h.symm

theorem adj_N (s : Bool) : (N o s)ᴴ = N o s := by simp only [N,Matrix.conjTranspose_sum,n_adj]

theorem N_plus_up : bracket (N o true) (TotalPlus o) = TotalPlus o := by
  simp [TotalPlus,plus,bracket_sum,N_bracket]

theorem N_plus_dn : bracket (N o false) (TotalPlus o) = -TotalPlus o := by
  simp [TotalPlus,plus,bracket_sum,N_bracket,Finset.sum_neg_distrib]

theorem N_minus_up : bracket (N o true) (TotalMinus o) = -TotalMinus o := by
  simp [TotalMinus,minus,bracket_sum,N_bracket,Finset.sum_neg_distrib]

theorem N_minus_dn : bracket (N o false) (TotalMinus o) = TotalMinus o := by
  simp [TotalMinus,minus,bracket_sum,N_bracket]

theorem plus_total : Commute (TotalPlus o) (N o true + N o false) := by
  symm
  apply sub_eq_zero.mp
  change bracket _ _ = _
  rw [show ∀ A B C : Operator X, bracket (A+B) C = bracket A C + bracket B C from
    fun _ _ _ => by unfold bracket; noncomm_ring,N_plus_up,N_plus_dn,add_neg_cancel]

theorem minus_total : Commute (TotalMinus o) (N o true + N o false) := by
  have h := congrArg Matrix.conjTranspose (plus_total o).eq
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_add,adj_N,adj_TotalPlus] at h
  exact h.symm

end Hubbard.Electron

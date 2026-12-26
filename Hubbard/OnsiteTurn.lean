module

public import Hubbard.BondMode
public import Hubbard.Records

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


open Record

def turn (i : X) (s : Bool) := bilinear o i s i (!s)

theorem turn_up (i : X) : turn o i true = plus o i := rfl
theorem turn_dn (i : X) : turn o i false = minus o i := rfl
theorem turn_adj (i : X) (s : Bool) : (turn o i s)ᴴ = turn o i (!s) := by
  rw [turn,bilinear_adj,turn,Bool.not_not]

theorem turn_n (i : X) (s t : Bool) :
    n o i t * turn o i s = if t=s then turn o i s else 0 := by
  have hh : n o i t * create o i s =
      (if t=s then create o i s else 0) + create o i s * n o i t := by
    rw [← sub_eq_iff_eq_add]
    change bracket _ _ = _
    simp [n,bilinear,create,destroy,bracket_E_c]
    split <;> simp_all
  rw [turn,bilinear,← mul_assoc,hh,add_mul,ite_mul,zero_mul,mul_assoc _ (n o i t)]
  by_cases h : t=s
  · subst t
    simp only [n,bilinear,create,destroy,← mul_assoc,c_nil,zero_mul,add_zero]
  have hx : t = !s := by cases s <;> cases t <;> simp_all
  rw [hx]
  simp [n,bilinear,create,destroy,mul_assoc,c_nil]

theorem proj_turn (i : X) (s t : Bool) :
    single o i t * turn o i s = if t=s then turn o i s else 0 := by
  rw [single,mul_assoc,sub_mul,one_mul,turn_n,mul_sub,turn_n]
  cases s <;> cases t <;> simp [turn_n]

theorem turn_proj (i : X) (s t : Bool) :
    turn o i s * single o i t = if t=(!s) then turn o i s else 0 := by
  have ha : (single o i t)ᴴ = single o i t := by
    rw [single,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,n_adj,n_adj,
      Matrix.conjTranspose_one,sub_mul,mul_sub,one_mul,mul_one,n_commute]
  rw [← ha,← Matrix.conjTranspose_conjTranspose (turn o i s),turn_adj,
    ← Matrix.conjTranspose_mul,proj_turn]
  split <;> simp

theorem split_good (i : X) : good i = single o i true + single o i false := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [single,good_action,Matrix.add_mulVec,← Matrix.mulVec_mulVec,
    n_eq,number_action,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.add_apply,Pi.sub_apply]
  cases a : σ (i,true) <;> cases b : σ (i,false) <;> simp [defect,a,b]

theorem turn_on (i : X) (s : Bool) :
    good i * turn o i s = turn o i s ∧ turn o i s * good i = turn o i s := by
  rw [split_good o,add_mul,mul_add,proj_turn,proj_turn,turn_proj,turn_proj]
  cases s <;> simp

theorem n_far {i j : X} (h : i ≠ j) (s t : Bool) : Commute (n o i s) (turn o j t) := by
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp [n,turn,bilinear,create,destroy,bracket_E_E,h]

theorem proj_far {i j : X} (h : i ≠ j) (s t : Bool) : Commute (single o i s) (turn o j t) :=
  (n_far o h s t).mul_left ((Commute.one_left _).sub_left (n_far o h (!s) t))

theorem turn_far {i j : X} (h : i ≠ j) (s t : Bool) : Commute (turn o i s) (turn o j t) := by
  apply sub_eq_zero.mp
  change bracket _ _ = _
  simp [turn,bilinear,create,destroy,bracket_E_E,h]

theorem turn_restore (i : X) (s : Bool) :
    turn o i s * turn o i (!s) = single o i s := by
  have hc : destroy o i (!s) * create o i (!s) = 1 - n o i (!s) := by
    rw [eq_sub_iff_add_eq]
    exact (car o (i,!s) (i,!s) false true).trans (ite_eq_left (by simp))
  have hv : Commute (n o i (!s)) (destroy o i s) := by
    apply sub_eq_zero.mp
    change bracket _ _ = _
    simp [n,bilinear,create,destroy,bracket_E_c]
  rw [turn,turn,Bool.not_not,bilinear,bilinear,mul_assoc,← mul_assoc (destroy o i (!s)),
    hc,((Commute.one_left _).sub_left hv).eq,← mul_assoc]
  rfl

theorem turn_nil (i : X) (s : Bool) : turn o i s * turn o i s = 0 := by
  have h : turn o i s * single o i s = 0 := by simp [turn_proj]
  calc
    _ = turn o i s * (single o i s * turn o i s) := by rw [proj_turn,ite_eq_left rfl]
    _ = 0 := by rw [← mul_assoc,h,zero_mul]

theorem proj_table (i : X) (s t : Bool) :
    single o i s * single o i t = if s=t then single o i s else 0 := by
  conv_lhs => rhs;rw [← turn_restore o i t]
  rw [← mul_assoc,proj_turn]
  split <;> simp_all [turn_restore]

theorem proj_self (i : X) (s : Bool) : (single o i s)ᴴ = single o i s := by
  rw [single,Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,n_adj,n_adj,
    Matrix.conjTranspose_one,sub_mul,mul_sub,one_mul,mul_one,n_commute]

theorem proj_norm (i : X) (s : Bool) : ‖single o i s‖ ≤ 1 :=
  Bound.proj (proj_self o i s) (by rw [proj_table,ite_eq_left rfl])

theorem turn_norm (i : X) (s : Bool) : ‖turn o i s‖ ≤ 1 := by
  have h := proj_norm o i (!s)
  rw [← turn_restore,Bool.not_not,← turn_adj o i s,Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg (turn o i s)]

theorem proj_aligned (i : X) (s : Bool) : Aligned (single o i s) :=
  fun k => (bad_n o k _ _).mul_right ((Commute.one_right _).sub_right (bad_n o k _ _))

theorem turn_aligned (i : X) (s : Bool) : Aligned (turn o i s) := by
  intro k
  by_cases h : k = i
  · subst k
    have ha := turn_on o i s
    exact show bad i * turn o i s = turn o i s * bad i by
      rw [show bad i = 1 - good i by simp [good],sub_mul,mul_sub,one_mul,mul_one,ha.1,ha.2]
  exact bad_bil_away o h h _ _

end Charge
end Hubbard.Electron

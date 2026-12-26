module

public import Hubbard.SpinEdge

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


variable {i : X} {S : Finset X}
open Record
variable {x y : X}

/-- One spin species, with the creation site first. -/
def rail (a : Bool) (x y : X) := bilinear o x a y a

def seat (x y : X) := single o x true * single o y false

theorem rail_sign (h : x ≠ y) :
    rail o true x y * rail o false y x = -oriented o x y := by
  rw [rail,rail,cross o h,ite_eq_right (by decide),zero_sub];rfl

theorem reverse_rail (h : x ≠ y) (a : Bool) :
    rail o a y x * rail o a x y = n o y a * (1-n o x a) := by
  rw [rail,rail,cross o h.symm,ite_eq_left rfl,mul_sub,mul_one];rfl

theorem rail_mask (h : x ≠ y) :
    active x y * rail o true x y =
      rail o true x y * (n o y false * (1-n o x false)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [active,rail,bilinear,create,destroy,← Matrix.mulVec_mulVec,good_action,
    c_action,n_eq,number_action,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply]
  cases a : σ (x,true) <;> cases b : σ (y,true) <;>
    cases c : σ (x,false) <;> cases d : σ (y,false) <;>
    simp [defect,h,h.symm,a,b,c,d]



theorem lower_rail (h : x ≠ y) :
    active x y * rail o true x y = -(oriented o x y * rail o false x y) := by
  rw [rail_mask o h,← reverse_rail o h,← mul_assoc,rail_sign o h,neg_mul]

theorem seat_left (h : x ≠ y) :
    seat o x y * oriented o x y = oriented o x y := by
  rw [seat,oriented,(proj_far o h.symm false true).mul_mul_mul_comm,
    proj_turn,proj_turn,ite_eq_left rfl,ite_eq_left rfl]

theorem seat_right (h : x ≠ y) :
    oriented o x y * seat o y x = oriented o x y := by
  rw [seat,proj_comm,oriented,(proj_far o h false false).symm.mul_mul_mul_comm,
    turn_proj,turn_proj]
  simp

theorem seat_cross (x y : X) : seat o x y * seat o y x = 0 := by
  rw [seat,seat,← mul_assoc,mul_assoc (single o x true),proj_table,
    ite_eq_right (by decide),mul_zero,zero_mul]



theorem seat_choose (x y : X) (A : Operator X) :
    seat o x y * chooseUp o x (bracket A (single o y true)) * seat o y x =
    seat o x y * A * seat o y x := by
  have hl : seat o x y * single o x true = seat o x y := by
    rw [seat,proj_comm, mul_assoc,proj_table,ite_eq_left rfl]
  have hr : single o x false * seat o y x = seat o y x := by
    rw [seat,proj_comm o y,← mul_assoc,proj_table,ite_eq_left rfl]
  have h0 : seat o x y * single o y true = 0 := by
    rw [seat,mul_assoc,proj_table,ite_eq_right (by decide),mul_zero]
  have h1 : single o y true * seat o y x = seat o y x := by
    rw [seat,← mul_assoc,proj_table,ite_eq_left rfl]
  rw [chooseUp,mul_assoc (seat o x y),mul_assoc _ (single o x false),hr,
    ← mul_assoc,← mul_assoc,hl,bracket,mul_sub,← mul_assoc _ (single o y true) A,
    h0,zero_mul,sub_zero,mul_assoc,mul_assoc,h1,mul_assoc]



variable {L : ℕ} (he : Even (L+3)) (ω : Ordering (Site L))
local notation "Λ" => squareBox he

/-- One resolved gate on the left and just one unresolved block on the right.
The derivative concerns the entire right block. -/
theorem one_block (d : Bond L) {x y : Site L}
    (h : (x=d.1 ∧ y=tip Λ d) ∨ (y=d.1 ∧ x=tip Λ d)) (R : Operator (Site L)) :
    seat ω x y * bracket (spinGenerator he ω) (seat ω y x * R) =
    (2:ℝ) • (oriented ω x y * R) := by
  have hn : x ≠ y := by
    have h' : d.1 ≠ tip Λ d := (squareBox he).ne _ _
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h'
    exact h'.symm
  have ht : seat ω x y * spinGenerator he ω * seat ω y x =
      (2:ℝ) • oriented ω x y := by
    rw [← seat_choose ω x y,single_edge he ω d h,mul_smul_comm,seat_left ω hn,
      smul_mul_assoc,seat_right ω hn]
  rw [bracket,mul_sub,← mul_assoc,← mul_assoc,
    ← mul_assoc (seat ω x y) (seat ω y x * R),← mul_assoc (seat ω x y) (seat ω y x),seat_cross,zero_mul,zero_mul,sub_zero,
    ht,smul_mul_assoc]


end Charge
end Hubbard.Electron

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


open Record


open Current
variable {i : X} {Ω : Set X}



theorem stick (h : j ≠ k) :
    oriented o i j * oriented o j k = oriented o i k * single o j false := by
  rw [oriented,oriented,oriented,mul_assoc,← mul_assoc (turn o j false),
    show turn o j false * turn o j true = single o j false from turn_restore o j false,
    (proj_far o h false false).eq,mul_assoc]

theorem stick_rev (h : i ≠ j) (g : i ≠ k) (l : j ≠ k) :
    oriented o j k * oriented o i j = oriented o i k * single o j true := by
  rw [oriented,oriented,oriented,(turn_far o g.symm false true).mul_mul_mul_comm,
    (turn_far o h.symm true true).eq,(turn_far o l.symm false false).eq,
    mul_assoc,← mul_assoc (turn o j true)]
  rw [show turn o j true * turn o j false = single o j true from turn_restore o j true,
    (proj_far o l true false).eq,mul_assoc]

theorem join_turn (h : i ≠ j) (g : i ≠ k) (l : j ≠ k) :
    oriented o i j * oriented o j k + oriented o j k * oriented o i j =
      oriented o i k * good j := by
  rw [stick o l,stick_rev o h g l,← mul_add,add_comm (single o j false),split_good o]

def tag (l : List X) := (l.map good).prod

theorem tag_cons (i : X) (l : List X) : tag (i::l) = good i * tag l := rfl

theorem tag_comm {B : Operator X} (h : ∀ i, Commute (bad i) B) (l : List X) :
    Commute (tag l) B := by
  induction l with
  | nil => exact Commute.one_left B
  | cons i l ih => exact ((Commute.one_left _).sub_left (h i)).mul_left ih

theorem tag_norm (l : List X) : ‖tag l‖ ≤ 1 := by
  induction l with
  | nil => simp [tag]
  | cons i l ih =>
    exact (Bound.mul (Bound.proj (good_adj i) (good_sq i)) ih).trans_eq (by norm_num)

variable {F : Slot X → Operator X} {n m u v : ℕ} {a b : ℝ}

theorem glue_cost (ha : Cost F Ω A n u a) (hb : Cost F Ω B m v b) :
    Cost F Ω (A*B+B*A) (n+m) (u+v) (2*a*b) := by
  have hh := (hb.mul ha).scale (-1)
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,Nat.add_comm m,Nat.add_comm v] at hh
  have he := (ha.mul hb).sub hh
  rw [sub_neg_eq_add] at he
  exact he.bound (by rw [abs_neg,abs_one];exact le_of_eq (by ring))

end Charge
end Hubbard.Electron

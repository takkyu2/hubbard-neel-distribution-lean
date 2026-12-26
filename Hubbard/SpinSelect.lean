module

public import Hubbard.ProjectedBond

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


def chooseUp (i : X) (B : Operator X) := single o i true * B * single o i false

theorem choose_null {i : X} (h : Commute (single o i true) B) : chooseUp o i B = 0 := by
  rw [chooseUp,h.eq,mul_assoc,proj_table,ite_eq_right (by decide),mul_zero]

theorem choose_add (i : X) (A B : Operator X) :
    chooseUp o i (A+B) = chooseUp o i A + chooseUp o i B := by rw [chooseUp,chooseUp,chooseUp,mul_add,add_mul]

theorem choose_sub (i : X) (A B : Operator X) :
    chooseUp o i (A-B) = chooseUp o i A - chooseUp o i B := by rw [chooseUp,chooseUp,chooseUp,mul_sub,sub_mul]

theorem orient_select (h : j ≠ k) : chooseUp o j (oriented o j k) = oriented o j k := by
  rw [chooseUp,oriented,← mul_assoc,proj_turn,ite_eq_left rfl,mul_assoc,
    ← (proj_far o h false false).eq,← mul_assoc,turn_proj,Bool.not_true,ite_eq_left rfl]

theorem orient_reverse (h : j ≠ k) : chooseUp o j (oriented o k j) = 0 := by
  rw [chooseUp,oriented,← mul_assoc,(proj_far o h true true).eq,mul_assoc (turn o k true),proj_turn,
    ite_eq_right (by decide),mul_zero,zero_mul]

theorem choose_bracket (i j : X) (B : Operator X) :
    chooseUp o i (bracket B (single o j true)) =
      bracket (chooseUp o i B) (single o j true) := by
  rw [chooseUp,chooseUp,bracket,bracket,mul_sub,sub_mul,
    ← mul_assoc, mul_assoc _ (single o j true),(proj_comm o j i true false).eq,
    ← mul_assoc _ (single o j true) B,(proj_comm o i j true true).eq]
  simp only [mul_assoc]

theorem selected_generator (G : Lattice X) (h : j ≠ k) :
    chooseUp o j (unperturbed o j k) = -(oriented o j k + oriented o j k) := by
  rw [unperturbed_spin o G h,choose_add,spinBond,choose_sub,
    choose_null o (classical_comm o j j k true).symm,choose_add,orient_select o h,
    orient_reverse o h,add_zero,zero_sub,neg_add]

theorem orient_read (h : j ≠ k) :
    bracket (oriented o j k) (single o k true) = oriented o j k := by
  rw [oriented,bracket,mul_assoc,turn_proj,Bool.not_false,ite_eq_left rfl,← mul_assoc _ (turn o j true),
    (proj_far o h.symm true true).eq,mul_assoc,proj_turn,ite_eq_right (by decide),
    mul_zero,sub_zero]

theorem extract_edge (G : Lattice X) (h : j ≠ k) :
    chooseUp o j (bracket (unperturbed o j k) (single o k true)) =
    -((2:ℝ) • oriented o j k) := by
  rw [choose_bracket,selected_generator o G h,show ∀ A B : Operator X,
    bracket (-A) B = -(bracket A B) from fun A B => by simp [bracket];abel,
    Current.left_add,orient_read o h,two_smul]

theorem extract_other (G : Lattice X) (hd : j ≠ k) {x y : X}
    (h : (x ≠ j ∧ x ≠ k) ∨ (y ≠ j ∧ y ≠ k)) :
    chooseUp o x (bracket (unperturbed o j k) (single o y true)) = 0 := by
  rcases h with h|h
  · rw [choose_bracket,choose_null o (spin_comm_off o G hd h.1 h.2 true).symm]
    simp [bracket]
  rw [show bracket (unperturbed o j k) (single o y true) = 0 from
    sub_eq_zero.mpr (spin_comm_off o G hd h.1 h.2 true)]
  simp [chooseUp]

variable {L : ℕ} (he : Even (L+3)) (ω : Ordering (Site L))
local notation "Λ" => squareBox he

def spinGenerator := -(Exchange.sum Λ (unperturbed ω))

theorem single_edge (d : Bond L) {x y : Site L}
    (h : (x=d.1 ∧ y=tip Λ d) ∨ (y=d.1 ∧ x=tip Λ d)) :
    chooseUp ω x (bracket (spinGenerator he ω) (single ω y true)) =
      (2:ℝ) • oriented ω x y := by
  have hn : d.1 ≠ tip Λ d := (squareBox he).ne _ _
  have hu : ∀ A B : Operator (Site L), bracket (-A) B = -(bracket A B) := by
    intro A B
    simp [bracket];abel
  rw [spinGenerator,hu,Exchange.sum,sum_bracket,chooseUp,mul_neg,neg_mul,
    Finset.mul_sum,Finset.sum_mul,Finset.sum_eq_single d]
  · change -chooseUp ω x (bracket (unperturbed ω d.1 (tip Λ d)) (single ω y true)) = _
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [extract_edge ω Λ hn,neg_neg]
    rw [unperturbed_swap,extract_edge ω Λ hn.symm,neg_neg]
  · intro f _ hf
    apply extract_other ω Λ (show f.1 ≠ tip Λ f from (squareBox he).ne _ _)
    have hu := unmatched he (Ne.symm hf)
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hu
    exact hu.symm
  simp

end Charge
end Hubbard.Electron

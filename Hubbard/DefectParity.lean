module

public import Hubbard.ChargeTree
public import Hubbard.Support

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


open Support
variable {i : X} {S : Finset X}

/-- The operator changes the defect bit by a definite parity at each site. -/
def Homogeneous (A : Operator X) := ∀ i, Commute (bad i) A ∨ Flips i A

theorem Homogeneous.product (ha : Homogeneous A) (hb : Homogeneous B) :
    Homogeneous (A*B) := by
  intro k
  rcases ha k with h|h <;> rcases hb k with g|g
  · exact Or.inl (h.mul_right g)
  · right
    rw [Flips,← mul_assoc,h.eq,mul_assoc,mul_assoc,← mul_add,g]
  · right
    rw [Flips,← mul_assoc,mul_assoc A,← g.eq,← mul_assoc A,← add_mul,h]
  exact Or.inl (h.pair g)

theorem Homogeneous.comm (ha : Homogeneous A) (hb : Homogeneous B) :
    Homogeneous (bracket A B) := by
  intro k
  rcases ha k with h|h <;> rcases hb k with g|g
  · exact Or.inl ((h.mul_right g).sub_right (g.mul_right h))
  · exact Or.inr (g.right h)
  · exact Or.inr (h.bracket g)
  exact Or.inl (h.even g)

theorem Homogeneous.adjoint (ha : Homogeneous A) : Homogeneous Aᴴ := by
  intro k
  rcases ha k with h|h
  · have hx := congrArg Matrix.conjTranspose h.eq
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,bad_adj] at hx
    exact Or.inl hx.symm
  right
  have hx := congrArg Matrix.conjTranspose h
  rwa [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    bad_adj,add_comm] at hx


theorem Homogeneous.scale (h : Homogeneous A) (z : ℝ) : Homogeneous (z • A) := by
  intro k
  rcases h k with q|q
  · exact Or.inl (q.smul_right z)
  right
  rw [Flips,mul_smul_comm,smul_mul_assoc,← smul_add,q]

theorem lower_parity (i : X) : Homogeneous (lower o i) := by
  intro k
  by_cases h : k=i
  · subst k
    right
    rw [Flips,lower_bad,zero_add,lower,mul_assoc,bad_sq]
  exact Or.inl (((bad_away o h true true).add_right
    (bad_away o h true false)).mul_right (bad_comm k i))

theorem transfer_parity (h : i ≠ j) : Homogeneous (Exchange.transfer o i j) := by
  intro k
  by_cases f : k=i
  · subst k; exact Or.inr (transfer_flip o h)
  by_cases g : k=j
  · subst k; rw [transfer_swap]; exact Or.inr (transfer_flip o h.symm)
  exact Or.inl (away o f g)

theorem edge_parity (h : i ≠ j) (e : Piece) : Homogeneous (edge o i j e) := by
  have hm := transfer_parity o h
  have ha : Homogeneous (active i j) := fun k =>
    Or.inl (((Commute.one_right _).sub_right (bad_comm k i)).mul_right
      ((Commute.one_right _).sub_right (bad_comm k j)))
  have hh : Homogeneous (1-active i j) := by
    intro k
    left
    exact (Commute.one_right _).sub_right
      (((Commute.one_right _).sub_right (bad_comm k i)).mul_right
        ((Commute.one_right _).sub_right (bad_comm k j)))
  cases e
  · exact hm.product ha
  · exact (hm.product ha).adjoint
  · rw [edge,rest_eq o h]
    exact (hh.product hm).product hh

theorem nested_parity (G : Lattice X) (i : X) (w : List (Letter X)) :
    Homogeneous (nested o G i w) := by
  induction w with
  | nil => exact lower_parity o i
  | cons a w ih => exact (edge_parity o (G.ne _ _) a.2).comm ih


end Charge
end Hubbard.Electron

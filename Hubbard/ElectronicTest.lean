module

public import Hubbard.DefectSupport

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
variable {o} {k' m N : ℕ}
open ChargeFlow

/-- Bounded electronic observable with a local support certificate. -/
structure Test (o : Ordering X) (m : ℕ) (A : Operator X) : Prop where
  parity : Homogeneous A
  bound : ‖A‖ ≤ 1
  support : ∃ S : Finset X, S.card ≤ m ∧ In o S A

def Meets (o : Ordering X) (m : ℕ) (A : Operator X) (i : X) :=
  ∃ S : Finset X, S.card ≤ m ∧ i ∈ S ∧ In o S A

def Fast (o : Ordering X) (m : ℕ) (A : Operator X) :=
  Test o m A ∧ ∃ i, Flips i A ∧ Meets o m A i

theorem Test.adjoint (h : Test o m A) : Test o m Aᴴ := by
  obtain ⟨S,hS,hs⟩ := h.support
  exact ⟨h.parity.adjoint, (Matrix.l2_opNorm_conjTranspose _).trans_le h.bound,
    S,hS,local_adj hs⟩

theorem Test.fast (h : Test o m A) (ha : ¬Aligned A) : Fast o m A := by
  obtain ⟨i,hi⟩ := not_forall.mp ha
  obtain ⟨S,hS,hs⟩ := h.support
  exact ⟨h,i,(h.parity i).resolve_left hi,S,hS,byContradiction fun he => hi (away_local hs he),hs⟩



def rightWord (o : Ordering X) (G : Lattice X) (A : Operator X) (i : X)
    (w : List (Letter X)) := A * (lower o i)ᴴ * nested o G i w

def leftWord (o : Ordering X) (G : Lattice X) (A : Operator X) (i : X)
    (w : List (Letter X)) := (nested o G i w)ᴴ * lower o i * A

theorem Test.rightWord_ok (h : Test o m A) (hs : Meets o m A i)
    (G : Lattice X) (w : List (Letter X)) :
    Test o (m+2*w.length) (((24:ℝ)^w.length)⁻¹ • rightWord o G A i w) := by
  refine ⟨((h.parity.product (lower_parity o i).adjoint).product
    (nested_parity o G i w)).scale _,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    have hl := (Matrix.l2_opNorm_conjTranspose _).trans_le (lower_norm o i)
    exact (Bound.mul (Bound.mul h.bound hl) (nested_bound o G i w)).trans_eq (by ring)
  obtain ⟨S,hS,hi,hin⟩ := hs
  obtain ⟨T,ht,ht',hw⟩ := grow o G hi w
  exact ⟨T,by omega,local_scale (((hin.mono ht).mul (local_adj
    (local_lower o (ht hi)))).mul hw) _⟩



theorem Test.leftWord_ok (h : Test o m A) (hs : Meets o m A i)
    (G : Lattice X) (w : List (Letter X)) :
    Test o (m+2*w.length) (((24:ℝ)^w.length)⁻¹ • leftWord o G A i w) := by
  obtain ⟨S,hS,hi,hin⟩ := hs
  have hm : Meets o m Aᴴ i := ⟨S,hS,hi,local_adj hin⟩
  simpa only [rightWord,Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,leftWord,mul_assoc] using
    (h.adjoint.rightWord_ok hm G w).adjoint

theorem separate (h : Flips i A) (o : Ordering X) (G : Lattice X) :
    A = rightWord o G A i [] + leftWord o G A i [] := by
  rw [rightWord,leftWord,nested,mul_assoc,lower_sq,add_comm,h]


end Charge
end Hubbard.Electron

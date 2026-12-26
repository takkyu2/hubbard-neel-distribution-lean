module

public import Hubbard.DefectSupport
public import Hubbard.HeatMode

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge
namespace Cut
variable {X : Type} [Fintype X] (o : Ordering X)
    {i j k : X} {Y : Finset X} {A : Operator X} {t u e : ℝ}

/-- Discard the defect bit at a site. On a defect, toggle its up mode
before testing the observable. This uses the full Fock space. -/
def eraseAt (i : X) : Operator X →ₗ[ℂ] Operator X where
  toFun A := good i * A * good i + (lower o i)ᴴ * A * lower o i
  map_add' A B := by simp only [mul_add,add_mul];abel
  map_smul' r A := by simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

theorem erase_positive (i : X) (h : A.PosSemidef) :
    (eraseAt o i A).PosSemidef := by
  have hh := h.conjTranspose_mul_mul_same (good i)
  rw [good_adj] at hh
  exact hh.add (h.conjTranspose_mul_mul_same _)

theorem erase_fix (hd : Commute (bad i) A) (hl : Commute (lower o i) A) :
    eraseAt o i A = A := by
  have hg : Commute (good i) A := (Commute.one_left A).sub_left hd
  change good i * A * good i + (lower o i)ᴴ * A * lower o i = _
  rw [mul_assoc,← hg.eq,← mul_assoc,good_sq,mul_assoc,← hl.eq,← mul_assoc,lower_sq,
    ← add_mul,good,sub_add_cancel,one_mul]

theorem erase_one (i : X) : eraseAt o i 1 = 1 :=
  erase_fix o (Commute.one_right _) (Commute.one_right _)

theorem erase_of_zero (h : good i * A * good i = 0) : eraseAt o i A = 0 := by
  have hh : good i * lower o i = lower o i := by
    rw [good,sub_mul,one_mul,lower_bad,sub_zero]
  have he : (lower o i)ᴴ * good i = (lower o i)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,good_adj] using congrArg Matrix.conjTranspose hh
  change good i * A * good i + (lower o i)ᴴ * A * lower o i = _
  rw [h,zero_add]
  calc
    _ = (lower o i)ᴴ * good i * A * (good i * lower o i) := by rw [he,hh]
    _ = 0 := by rw [mul_assoc _ A,← mul_assoc A,mul_assoc _ (good i),← mul_assoc (good i),← mul_assoc (good i) A,h,
      zero_mul,mul_zero]

theorem erase_bad (i j : X) : eraseAt o i (bad j) = if j = i then 0 else bad j := by
  split
  next h =>
    subst j
    exact erase_of_zero o (by rw [good_bad,zero_mul])
  next h =>
    apply erase_fix o (bad_comm ..)
    exact (((bad_away o h true true).add_right (bad_away o h true false)).mul_right
      (bad_comm j i)).symm

theorem erase_touch (h : i ≠ j) : eraseAt o i (transfer o i j) = 0 := by
  apply erase_of_zero
  rw [mul_assoc,← flip o h,← mul_assoc,good_bad,zero_mul]

theorem erase_far (hi : k ≠ i) (hj : k ≠ j) : eraseAt o k (transfer o i j) = transfer o i j := by
  refine erase_fix o (away o hi hj) ?_
  rw [← edge_sum o i j]
  exact Commute.sum_right _ _ _ fun e _ => lower_far o hi hj e

theorem erase_transfer (k : X) (h : i ≠ j) :
    eraseAt o k (Exchange.transfer o i j) =
      if i = k ∨ j = k then 0 else Exchange.transfer o i j := by
  split
  next ht =>
    rcases ht with rfl|rfl
    · exact erase_touch o h
    rw [transfer_swap]
    exact erase_touch o h.symm
  next ht =>
    simp only [not_or] at ht
    exact erase_far o (Ne.symm ht.1) (Ne.symm ht.2)

variable (G : Lattice X)

def retained (Y : Finset X) (t u e : ℝ) : Operator X :=
  (↑u/2:ℂ) • (∑ i, if i ∈ Y then 0 else bad i) -
  (t:ℂ) • (∑ a : Edge X, if a.1 ∈ Y ∨ tip G a ∈ Y then 0 else
    Exchange.transfer o a.1 (tip G a)) - (e:ℂ) • 1

theorem retained_empty (t u e : ℝ) :
    retained o G ∅ t u e = Current.shifted G o t u e := by
  simp only [retained,Finset.notMem_empty,or_self,ite_false,sum_bad o,
    Current.shifted,centered,H,← sum_transfer o G,Exchange.sum]
  module

theorem retained_insert (i : X) (Y : Finset X) (t u e : ℝ) :
    eraseAt o i (retained o G Y t u e) = retained o G (insert i Y) t u e := by
  have h₁ (j : X) : eraseAt o i (if j ∈ Y then 0 else bad j) =
      (if j ∈ insert i Y then 0 else bad j) := by
    simp only [apply_ite (eraseAt o i),map_zero,erase_bad,Finset.mem_insert]
    split_ifs <;> grind
  have h₂ (a : Edge X) :
      eraseAt o i (if a.1 ∈ Y ∨ tip G a ∈ Y then 0 else Exchange.transfer o a.1 (tip G a)) =
      (if a.1 ∈ insert i Y ∨ tip G a ∈ insert i Y then 0 else
        Exchange.transfer o a.1 (tip G a)) := by
    have h : a.1 ≠ tip G a := G.ne a.1 a.2
    simp only [apply_ite (eraseAt o i),map_zero,erase_transfer o i h,Finset.mem_insert]
    split_ifs <;> grind
  simp only [retained,map_sub,map_smul,map_sum,h₁,h₂,erase_one]

theorem retained_psd (h : (Current.shifted G o t u e).PosSemidef) (Y : Finset X) :
    (retained o G Y t u e).PosSemidef := by
  induction Y using Finset.induction_on with
  | empty => rwa [retained_empty]
  | insert i Y _ ih =>
    rw [← retained_insert]
    exact erase_positive o i ih

end Cut
end Hubbard.Electron

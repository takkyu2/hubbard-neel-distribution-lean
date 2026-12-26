module

public import Hubbard.BinaryAxis

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

def toggle (i : X) : Equiv.Perm (Config X) where
  toFun p j := if j=i then !(p j) else p j
  invFun p j := if j=i then !(p j) else p j
  left_inv p := by funext j;by_cases h : j=i <;> simp [h]
  right_inv p := by funext j;by_cases h : j=i <;> simp [h]

omit [Fintype X] in
theorem toggle_apply (p : Config X) (i j : X) :
    toggle i p j = if j=i then !(p j) else p j := rfl

theorem binary_sum (f : X → Bool → Operator X) (l : List X) (hl : l.Nodup) :
    (2:ℂ)^l.length • (∑ p : Config X, Factor.sequence f l p) =
    (↑(Fintype.card (Config X)):ℂ) • (l.map fun i => f i true + f i false).prod := by
  induction l with
  | nil =>
    simp only [Factor.sequence,List.map_nil,List.prod_nil,List.length_nil,pow_zero,one_smul,
      Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have he (p : Config X) :
        Factor.sequence f (i::l) p + Factor.sequence f (i::l) (toggle i p) =
          (f i true+f i false) * Factor.sequence f l p := by
      have hu : Factor.sequence f l (toggle i p) = Factor.sequence f l p :=
        Factor.sequence_equal f l fun j hj => by
          rw [toggle_apply,ite_eq_right (show j ≠ i by rintro rfl;contradiction)]
      change f i (p i) * Factor.sequence f l p + f i (toggle i p i) * Factor.sequence f l (toggle i p) = _
      rw [hu,toggle_apply,ite_eq_left rfl,add_mul]
      cases p i <;> simp [add_comm]
    have h := congrArg (fun F : Config X → Operator X => ∑ p, F p) (funext he)
    rw [Finset.sum_add_distrib,Equiv.sum_comp,← Finset.mul_sum,← two_smul ℂ] at h
    rw [List.length_cons,pow_succ,mul_smul,h,← Matrix.mul_smul,ih hl,Matrix.mul_smul]
    rfl

theorem binary (f : X → Bool → Operator X) :
    (∑ p : Config X, Factor.sequence f Finset.univ.toList p) =
    (Finset.univ.toList.map fun i => f i true + f i false).prod := by
  have he := binary_sum f _ (Finset.nodup_toList Finset.univ)
  have hc : Fintype.card (Config X) = 2^Fintype.card X := by
    simp [Config]
  rw [Finset.length_toList,Finset.card_univ,hc,Nat.cast_pow,Nat.cast_ofNat] at he
  exact smul_right_injective _ (by norm_num : (2:ℂ)^Fintype.card X ≠ 0) he

def stack (r : Space X) (l : List X) (q : Config X) :=
  Factor.sequence (fun i => axisP G o i (r i)) l q

def atom (r : Space X) (q : Config X) := stack G o r Finset.univ.toList q

theorem stack_cons (r : Space X) (i : X) (l : List X) (q : Config X) :
    stack G o r (i::l) q = axisP G o i (r i) (q i) * stack G o r l q := rfl

theorem atom_sum (r : Space X) : ∑ q, atom G o r q = 1 := by
  unfold atom stack
  rw [binary]
  simp [axisP_sum]

@[fun_prop] theorem atom_cont (q : Config X) : Continuous (fun r => atom G o r q) := by
  suffices ∀ l, Continuous (fun r => stack G o r l q) from this _
  intro l
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    simp_rw [stack_cons]
    exact ((axisP_cont G o i (q i)).comp (continuous_apply i)).mul ih

theorem stack_comm (r : Space X) (l : List X) (q : Config X)
    (h : ∀ i ∈ l, Commute A (axisP G o i (r i) (q i))) :
    Commute A (stack G o r l q) := by
  apply Commute.list_prod_right
  intro U hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  exact h i hi

theorem stack_away (r : Space X) {l : List X} (q : Config X) (hi : i ∉ l) (s : Bool) :
    Commute (axisP G o i (r i) s) (stack G o r l q) :=
  stack_comm G o r l q fun j hj => axisP_pair G o (by rintro rfl;contradiction) _ _ _ _

theorem stack_adj (r : Space X) {l : List X} (hl : l.Nodup) (q : Config X) :
    (stack G o r l q)ᴴ = stack G o r l q := by
  induction l with
  | nil => exact Matrix.conjTranspose_one
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [stack_cons,Matrix.conjTranspose_mul,ih hl,axisP_adj,(stack_away G o r q hi _).eq]

theorem stack_sq (r : Space X) {l : List X} (hl : l.Nodup) (q : Config X) :
    stack G o r l q * stack G o r l q = stack G o r l q := by
  induction l with
  | nil => exact one_mul _
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [stack_cons,mul_assoc,← mul_assoc (stack G o r l q),← (stack_away G o r q hi _).eq,
      mul_assoc _ (stack G o r l q),ih hl,← mul_assoc,axisP_table,ite_eq_left rfl]

end Readout
end Hubbard.Electron

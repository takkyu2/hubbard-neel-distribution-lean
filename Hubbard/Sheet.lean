module

public import Hubbard.Vertical

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)


abbrev Space (X : Type) := X → Axis

abbrev base (X : Type) [Fintype X] (p : ProbabilityMeasure Axis) :=
  Factor.law X (ref p)

def parts (l : List X) (r : Space X) : Operator X :=
  Factor.sequence (localOp G o) l r

def sheet (r : Space X) : Operator X := parts G o Finset.univ.toList r

def quantize (p : ProbabilityMeasure Axis) (f : Space X → ℂ) :=
  ∫ r, f r • sheet G o r ∂base X p

@[fun_prop] theorem sheet_cont : Continuous (sheet G o) :=
  Factor.continuous_sequence (cont_local G o) _



theorem perm {l k : List X} (hl : l.Nodup) (h : l.Perm k) (r : Space X) :
    parts G o l r = parts G o k r := by
  apply List.Perm.prod_eq' (h.map _)
  exact List.pairwise_map.mpr (hl.pairwise_of_forall_ne (fun i _ j _ hij => local_comm G o _ _ hij))

theorem parts_positive (l : List X) (hl : l.Nodup) (r : Space X) : 0 ≤ parts G o l r := by
  induction l with
  | nil => exact zero_le_one
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    apply Commute.mul_nonneg (local_positive G o i (r i)).nonneg (ih hl)
    apply Commute.list_prod_right
    intro A hA
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hA
    exact local_comm G o _ _ (by rintro rfl;contradiction)

theorem sheet_positive (r : Space X) : (sheet G o r).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (parts_positive G o _ (Finset.nodup_toList _) r)


theorem joint (p : ProbabilityMeasure Axis) (f : X → Axis → ℂ)
    (hf : ∀ i, Continuous (f i)) (l : List X) (hl : Finset.univ.toList.Perm l) :
    quantize G o p (Factor.sequence f l) = (l.map fun i => read G o p i (f i)).prod := by
  let : Inhabited Axis := ⟨⟨(0,1),by simp⟩⟩
  let : MeasurableSpace (Operator X) := borel _
  let : BorelSpace (Operator X) := ⟨rfl⟩
  let g (i : X) (d : Axis) := f i d • localOp G o i d
  have hg (i : X) : Continuous (g i) := (hf i).smul (cont_local G o i)
  have ht (k : List X) (r : Space X) :
      Factor.sequence f k r • parts G o k r = Factor.sequence g k r := by
    induction k with
    | nil => simp [parts,Factor.sequence]
    | cons i k ih =>
      change (f i (r i) * Factor.sequence f k r) •
        (localOp G o i (r i) * parts G o k r) = g i (r i) * Factor.sequence g k r
      rw [← ih,show g i (r i) = f i (r i) • localOp G o i (r i) from rfl,smul_mul_assoc,mul_smul_comm,mul_smul]
  unfold quantize sheet
  simp_rw [perm G o (Finset.nodup_toList _) hl,ht]
  exact Factor.expected hg l (hl.nodup (Finset.nodup_toList _))

end Readout
end Hubbard.Electron

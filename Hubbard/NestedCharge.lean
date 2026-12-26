module

public import Hubbard.ChargeEdges
public import Hubbard.Grand

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)



abbrev Letter (X : Type) := Edge X × Piece

variable (G : Lattice X)

def move (a : Letter X) := edge o a.1.1 (tip G a.1) a.2

def depth : List (Letter X) → ℤ
  | [] => -1
  | a::w => height a.2 + depth w

def nested (i : X) : List (Letter X) → Operator X
  | [] => lower o i
  | a::w => bracket (move o G a) (nested i w)

theorem nested_level (i : X) (w : List (Letter X)) :
    Level (nested o G i w) (depth w) ∧ Odd (depth w) := by
  induction w with
  | nil => exact ⟨lower_level o i,show Odd (-1:ℤ) from ⟨-1,by norm_num⟩⟩
  | cons a w ih => exact shifted_gap o (G.ne _ _) a.2 ih.1 ih.2

theorem nested_bound (i : X) (w : List (Letter X)) : ‖nested o G i w‖ ≤ 24^w.length := by
  induction w with
  | nil => simpa [nested] using lower_norm o i
  | cons a w ih =>
    have h : ‖move o G a‖ ≤ 12 := edge_norm o _ _ _
    rw [nested,bracket,List.length_cons,pow_succ]
    exact (norm_sub_le _ _).trans (((add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans
      (add_le_add (mul_le_mul h ih (norm_nonneg _) (by norm_num))
        (mul_le_mul ih h (norm_nonneg _) (by positivity)))).trans_eq (by ring))

theorem hop_sum : ∑ a, move o G a = hopping G o := by
  rw [← sum_transfer o G,Fintype.sum_prod_type]
  simp only [move,edge_sum,Exchange.sum]

theorem centered_eq (r : ℝ) :
    centered G o r 1 = atomic X - (r:ℂ) • hopping G o := by
  rw [centered,H,atomic,count,sum_bad o,Complex.ofReal_one]
  module

theorem ad_centered (r : ℝ) (i : X) (w : List (Letter X)) :
    bracket (centered G o r 1) (nested o G i w) =
    ((depth w:ℂ)/2) • nested o G i w - (r:ℂ) • ∑ a, nested o G i (a::w) := by
  rw [centered_eq,Current.left_sub,(nested_level o G i w).1.energy,Current.left_smul,
    ← hop_sum o G,sum_bracket]
  rfl

end Charge
end Hubbard.Electron

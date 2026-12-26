module

public import XXZ.FilmCharge

/-!
Memory-bounded factorization of the planar trial-state contraction.
The original contraction and its observable are unchanged.
-/
@[expose] public section
noncomputable section
open SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Transfer
namespace SquareBand.Film

def singleStage (r n g : ℕ) (p : Rows) (xs ys : Slices) (z : Rows) :=
  promote r n g p xs ys = z ∧ inspect r n g p xs ys = true

theorem fourStages {r n g : ℕ} {p : Rows} {xs ys : Bool → Slices} {f : Bool → Bool → Rows}
    (h : ∀ x y, singleStage r (4^n) g p (xs x) (ys y) (f x y)) :
    quartet r n g p xs ys = combine r (4^n) g f ∧ approved r n g p xs ys = true := by
  constructor
  · exact congrArg (combine r (4^n) g) (funext fun x => funext fun y => (h x y).1)
  · exact List.all_eq_true.mpr fun x _ => List.all_eq_true.mpr fun y _ => (h x y).2

def packR (q : Rows) := wide 96 208 64 6 (indirect 32 64 q)

def batch (p u : Rows) (i n : ℕ) :=
  (List.range' i n).map fun x =>
    fastRow 96 96 208 64 (sections 96 32 (panel 96 256 32 5 x p)) u

theorem batch_join {p u x y : Rows} {i n m : ℕ}
    (ha : batch p u i n = x) (hb : batch p u (i+n) m = y) :
    batch p u i (n+m) = x ++ y := by
  subst x y
  simp only [batch,← List.map_append,List.range'_append_1]

theorem contract_batches {p q u x : Rows} (hq : packR q = u)
    (h : batch p u 0 256 = x) : contractRow 32 3 p q = permute 3 x := by
  subst u x
  unfold contractRow
  change permute 3 (contract 32 256 64 p q) = _
  simp only [batch,packR,contract,product,direct,fast,List.map_map,Function.comp_def,
    List.range_eq_range']

end SquareBand.Film

module

public import XXZ.TraceTable

@[expose] public section
noncomputable section

namespace XY.Square.Bands.Spins
open Dots

theorem split_outer (d : Names) (R : Library) (f : Dots.Index) (r l m : Terms)
    (v w : List ℕ) (h : l.length = v.length) :
    outer d R f r (l++m) (v++w) =
      sumR (outer d R f r l v) (outer d R f r m w) := by
  induction l generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    simp [outer,sumR,blank]
  | cons a l ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have hl := Nat.succ.inj h
      have ha (i j k : Report) : sumR i (sumR j k) = sumR (sumR i j) k := by
        have hc (x y z : ℕ) : Nat.add (Nat.add x y) z = Nat.add x (Nat.add y z) :=
          Nat.add_assoc x y z
        simp only [sumR,Bool.and_assoc,add_assoc,hc]
      simp only [List.cons_append,outer,List.headD_cons,List.tail_cons]
      rw [ih v hl,ha]

end XY.Square.Bands.Spins

module

public import Hubbard.Trial.PanelsBalance

@[expose] public section
noncomputable section

namespace XY.Square.Dots.Atlas.Singlet

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

-- XXZ.Atlas.First
noncomputable def agreesWith (p : Report) (a : ℤ) (n : ℕ) :=
  p.ok && (p.out == a) && Nat.beq p.cost n

structure Paid (p : Pages) (k : ℕ) where
  amount : Report
  checked : p k = amount

noncomputable def paid {p : Pages} {k : ℕ} (a : ℤ) (n : ℕ) (h : agreesWith (p k) a n) : Paid p k :=
  ⟨⟨true,a,n⟩,by
    simp only [agreesWith,Bool.and_eq_true,beq_iff_eq,Nat.beq_eq] at h
    rw [← h.1.1,← h.1.2,← h.2]⟩

noncomputable def merge {p q k} (a : Paid p k) (b : Paid q k) : Paid (join p q) k :=
  ⟨sumR a.amount b.amount,congrArg₂ sumR a.checked b.checked⟩

noncomputable def stitch {p q r k} (a : Paid p k) (b : Paid q k) (c : Paid r k) : Paid (forms p q r) k :=
  merge (merge a (show Paid (times 2 q) k from
    ⟨mulR 2 b.amount,congrArg (mulR 2) b.checked⟩)) c

noncomputable def summary (k : ℕ) (x : Paid gainScalar k) (y : Paid gainVector k) : Report :=
  balance 16777216 (spread invoice)
    (join (join (fun _ => x.amount) (fun _ => y.amount)) (join gainWall (join gainStrip allLines)))
    constantTerm energy remainder k

theorem first {k} (x : Paid gainScalar k) (y : Paid gainVector k) (h : closed (summary k x y)) :
    Verified (closed ∘ signed) k 1 := by
  intro j ha hb
  have : j = k := by omega
  subst j
  simp only [summary,balance,join,times,← x.checked,← y.checked] at h
  exact h

end XY.Square.Dots.Atlas.Singlet

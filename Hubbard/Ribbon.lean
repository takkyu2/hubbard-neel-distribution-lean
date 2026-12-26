module

public import Hubbard.LocalCAR
public import Hubbard.SignShift

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}
variable {Z : Finset X}
open Support
variable {r e t u : ℝ}
variable {H Q : Operator X}

/-- Time and whether the distinguished insertion at time zero has passed. -/
abbrev Stamp := ℝ × Bool
def prior : Stamp := (0,false)
def past : Stamp := (0,true)

/-- One extra potential argument per branch, initially set to zero. -/
abbrev Sheet (I X : Type) := I → Operator X → Operator X

def put (I : Type) (A : Operator X) : Sheet I X := fun _ _ => A

def hold (H : Operator X) (F : I → Operator X) (s : ℝ) : Sheet I X :=
  fun i D => heat (H+F i+D) s

def readout (L : Sheet I X) : I → Operator X := fun i => L i 0

/-- An exterior history. The central product occurs exactly once on paths
from a false stamp to a true stamp. During holds the last argument of the
sheet permits applying a new potential throughout the segment. -/
inductive Ribbon (Λ : Lattice X) (H P : Operator X) (M : Submonoid (I → ℂ))
    (Y : Finset X) : Stamp → Stamp → Sheet I X → Prop
  | wait {p q : Stamp} (ht : p.1 ≤ q.1) (he : p.2 = q.2) {F : I → Operator X}
      (h : Permitted (spinOrder X) M Yᶜ F) :
      Ribbon Λ H P M Y p q (hold H F (q.1-p.1))
  | event {p : Stamp} {B : Operator X} (h : Entry Λ B 1) (hg : Protect (spinOrder X) Y B) :
      Ribbon Λ H P M Y p p (put I B)
  | pivot : Ribbon Λ H P M Y prior past (put I P)
  | join {p q w : Stamp} {L R : Sheet I X}
      (hl : Ribbon Λ H P M Y p q L) (hr : Ribbon Λ H P M Y q w R) :
      Ribbon Λ H P M Y p w (L*R)

variable {p q w : Stamp} {L R : Sheet I X}

omit [Fintype I] in
theorem Ribbon.id : Ribbon Λ H P M Y p p 1 :=
  Ribbon.event Entry.one (fun _ _ _ _ => Commute.one_left _)

omit [Fintype I] in
theorem Ribbon.time (h : Ribbon Λ H P M Y p q L) : p.1 ≤ q.1 := by
  induction h with
  | wait t _ _ => exact t
  | event => exact le_rfl
  | pivot => exact le_rfl
  | join _ _ g k => exact g.trans k

omit [Fintype I] in
theorem Ribbon.flag (h : Ribbon Λ H P M Y p q L) : p.2 ≤ q.2 := by
  induction h with
  | wait _ t _ => exact t.le
  | event => exact le_rfl
  | pivot => decide
  | join _ _ g k => exact g.trans k

omit [Fintype I] in
theorem Ribbon.change (h : Ribbon Λ H P M Y p q L) (he : p.2 = q.2) (Q : Operator X) :
    Ribbon Λ H Q M Y p q L := by
  induction h with
  | wait t b h => exact .wait t b h
  | event h hg => exact .event h hg
  | pivot => contradiction
  | join l r g k =>
    have hl := l.flag.antisymm (r.flag.trans he.ge)
    exact (g hl).join (k (hl.symm.trans he))

omit [Fintype I] in
theorem Ribbon.open_at (h : Ribbon Λ H (A*P) M Y p q L)
    (hp : p.2 = false) (hq : q.2 = true) :
    ∃ U V, Ribbon Λ H P M Y p prior U ∧ Ribbon Λ H P M Y prior q V ∧ L = U * put I A * V := by
  induction h with
  | wait _ he => simp [hp,hq] at he
  | event => simp [hp] at hq
  | pivot => exact ⟨1,put I P,.id,.pivot,by rw [one_mul];rfl⟩
  | @join p b q l r hl hr il ir =>
    cases hb : b.2 with
    | false =>
      obtain ⟨u,v,hu,hv,he⟩ := ir hb hq
      exact ⟨l*u,v,(hl.change (hp.trans hb.symm) P).join hu,hv,by rw [he];simp only [mul_assoc]⟩
    | true =>
      obtain ⟨u,v,hu,hv,he⟩ := il hp hb
      exact ⟨u,v*r,hu,hv.join (hr.change (hb.trans hq.symm) P),by rw [he,mul_assoc]⟩

omit [Fintype I] in
theorem Ribbon.shrink (h : Ribbon Λ H P M Y p q L) (hz : Z ⊆ Y) :
    Ribbon Λ H P M Z p q L := by
  induction h with
  | wait t b h => exact .wait t b (h.mono (Finset.compl_subset_compl.mpr hz))
  | event h hg => exact .event h (hg.mono hz)
  | pivot => exact .pivot
  | join _ _ g k => exact g.join k

end Branch
end Record
end Hubbard.Electron

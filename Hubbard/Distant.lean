module

public import Hubbard.Protected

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

theorem twisted_letter (o : Ordering X) (hi : i ∉ Y) (s b : Bool) :
    Protect o Y (globalSign X * c o (i,s) b) := by
  intro j hj v a
  have hh : (i,s) ≠ (j,v) := by grind
  rw [Commute,SemiconjBy,mul_assoc,c_swap o hh,mul_neg,← mul_assoc,global_odd,neg_mul,
    neg_neg,mul_assoc]

theorem mask_far (h : Charge.Mask.Product Y A) (hd : Disjoint Y Z) : Protect o Z A := by
  induction h with
  | constant z _ => exact fun _ _ _ _ => (Commute.one_left _).smul_left _
  | @site i hi f hf =>
    intro j hj s b
    exact Charge.Mask.far o (i:=i) (j:=j) (fun he => Finset.disjoint_left.mp hd hi (he.symm ▸ hj)) s b _
  | mul _ _ ih ig => exact ih.mul ig

theorem single_far (o : Ordering X) (hi : i ∉ Y) (s : Bool) :
    Protect o Y (Record.single o i s) := by
  intro j hj v b
  have hh (z : Bool) : Commute (n o i z) (c o (j,v) b) := by
    have hn : (i,z) ≠ (j,v) := by grind
    rw [n,bilinear,create,destroy,Commute,SemiconjBy,mul_assoc,c_swap o hn,
      mul_neg,← mul_assoc,c_swap o hn,neg_mul,neg_neg,mul_assoc]
  exact (hh s).mul_left ((Commute.one_left _).sub_left (hh (!s)))

omit [Fintype I] in
theorem permitted_far (h : Permitted o M Y F) (hd : Disjoint Y Z) (k : I) :
    Protect o Z (F k) := by
  obtain ⟨w,_,hs,hf⟩ := h
  intro j hj v b
  rw [hf,penalty]
  apply Commute.sum_left
  intro p _
  by_cases hp : p.1 ∈ Y
  · exact (single_far o (Finset.disjoint_left.mp hd hp) _ j hj _ _).smul_left _
  simp [hs _ hp,Commute,SemiconjBy]

/-- The untwisted insertion has a definite global parity. Twisting the
odd case on the right by the global sign produces a commuting insertion. -/
def Distant (o : Ordering X) (Z : Finset X) (A : Operator X) :=
  Protect o Z A ∨ Protect o Z (A * globalSign X)

theorem distant_patch (h : Patch o Λ Y A) (hd : Disjoint Y Z) : Distant o Z A := by
  have hh (i) (hi : i ∈ Z) (s b) :
      globalSign X * c o (i,s) b * A = A * (globalSign X * c o (i,s) b) :=
    ((twisted_letter o (Finset.disjoint_right.mp hd hi) s b).patch h).eq
  rcases global_definite h.parity with he|he
  · left
    intro i hi s b
    have ht := hh i hi s b
    rw [mul_assoc,← mul_assoc A,← he.eq,mul_assoc] at ht
    have ha := congrArg (globalSign X * ·) ht
    simp only [← mul_assoc,global_square,one_mul] at ha
    exact ha.symm
  · right
    intro i hi s b
    rw [Commute,SemiconjBy,mul_assoc,← hh i hi s b,global_odd,neg_mul,mul_assoc,he,mul_neg,
      neg_neg]

theorem Distant.cc (h : Distant o Z A) : Distant o Z (Signal.cc A) := by
  rcases h with h|h
  · exact Or.inl h.cc
  right
  simpa only [map_mul,global_real] using h.cc

end Branch
end Record
end Hubbard.Electron

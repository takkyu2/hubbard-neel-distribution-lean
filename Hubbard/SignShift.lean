module

public import Hubbard.Distant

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

theorem global_bil (o : Ordering X) (i j : X) (s b : Bool) :
    Commute (globalSign X) (bilinear o i s j b) := by
  rw [bilinear,create,destroy,Commute,SemiconjBy,← mul_assoc,global_odd,neg_mul,
    mul_assoc,global_odd,mul_neg,neg_neg,mul_assoc _ _ (globalSign X)]

theorem global_single (o : Ordering X) (i : X) (s : Bool) :
    Commute (globalSign X) (Record.single o i s) :=
  (global_bil o i i s s).mul_right
    ((Commute.one_right _).sub_right (global_bil o i i (!s) (!s)))

theorem global_penalty (o : Ordering X) (w : X × Bool → ℂ) :
    Commute (globalSign X) (penalty o w) :=
  Commute.sum_right _ _ _ fun _ _ => (global_single o _ _).smul_right _

omit [Fintype I] in
theorem global_permitted (h : Permitted o M Y F) (k : I) :
    Commute (globalSign X) (F k) := by
  obtain ⟨w,_,_,hf⟩ := h
  rw [hf]
  exact global_penalty ..

theorem global_hamiltonian (Λ : Lattice X) (o : Ordering X) (r u e : ℝ) :
    Commute (globalSign X) (Current.shifted Λ o r u e) := by
  have hh : Commute (globalSign X) (-Current.shifted Λ o r u e) := by
    rw [Support.decompose]
    apply Commute.add_right _ ((Commute.one_right _).smul_right _)
    apply Commute.sum_right
    intro q _
    apply Commute.add_right
    · apply Commute.smul_right
      apply Commute.sum_right
      intro s _
      exact (global_bil ..).add_right (global_bil ..)
    exact ((global_single ..).add_right (global_single ..)).smul_right _
  simpa only [neg_neg] using hh.neg_right

theorem global_heat {H : Operator X} (hh : Commute (globalSign X) H) (s : ℝ) :
    Commute (globalSign X) (heat H s) := (hh.neg_right.smul_right s).exp_right

def dressed (A : Operator X) := globalSign X * A * globalSign X

theorem Protect.dressed (h : Protect o Y A) : Protect o Y (Branch.dressed A) := by
  intro i hi s b
  rw [Branch.dressed,Commute,SemiconjBy,mul_assoc,global_odd,mul_neg,mul_assoc,
    ← mul_assoc A,(h i hi s b).eq,← mul_assoc (globalSign X) _ (globalSign X),
    ← mul_assoc _ _ A,global_odd,neg_mul,neg_mul,neg_neg]
  simp only [mul_assoc]

theorem Entry.dressed (h : Entry Λ A 1) : Entry Λ (Branch.dressed A) 1 :=
  ((global_entry _).prod h).prod (global_entry _)

theorem dressed_mul (A B : Operator X) : dressed (A*B) = dressed A * dressed B := by
  unfold dressed
  simp only [← mul_assoc]
  rw [mul_assoc _ (globalSign X) (globalSign X),global_square,mul_one]

theorem dressed_eq (h : Commute (globalSign X) A) : dressed A = A := by
  rw [dressed,h.eq,mul_assoc,global_square,mul_one]

theorem dressed_twice (A : Operator X) : dressed (dressed A) = A := by
  rw [dressed,dressed,← mul_assoc,← mul_assoc,global_square,one_mul,mul_assoc,global_square,mul_one]

end Branch
end Record
end Hubbard.Electron

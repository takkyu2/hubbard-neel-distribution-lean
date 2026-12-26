module

public import Hubbard.InterfaceHeat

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
variable {p q w : Stamp} {L R : Sheet I X}
variable {C : ℝ} {z : I → ℂ}
local notation "Γ" => globalSign X
variable {U V : I × Face → Operator X} {x : ℂ} {N : ℝ}
    {ℓ : Operator X →L[ℝ] ℝ}
namespace Exterior
variable {D : Exterior Λ H Y I}
open Set
variable {l m : ℝ → Sheet I X} {A₀ A₁ : Operator X}
    {g : ℝ → Operator X} {s : ℝ}

omit [Fintype I] in
theorem hold_zero (H : Operator X) (F : I → Operator X) : hold H F 0 = 1 := by
  funext i A
  exact Flow.zero _

theorem Cut.wait (he : p.2 = q.2)
    (hf : Permitted (spinOrder X) D.M (Y ∪ D.Z)ᶜ F) :
    Cut D p q (hold H F (q.1-p.1)) (fun t => hold H F (t-p.1))
      (fun t => hold H F (q.1-t)) where
  split := by
    intro s hs
    refine ⟨(s,p.2),rfl,.wait (p:=p) (q:=(s,p.2)) hs.1 rfl hf,.wait (p:=(s,p.2)) hs.2 he hf,?_⟩
    funext i A
    exact heat_split _ p.1 q.1 s
  start := by simp [hold_zero]
  finish := by
    intro i A₀ A₁ B _
    simp only [sub_self,hold_zero,Pi.one_apply,mul_one]
  move := by
    intro s hs i A₀ A₁ g B hg hn _
    exact heat_transport H (F i) A₀ A₁ p.1 q.1 hg
      (hn _ (permitted_far hf (by
        apply Finset.disjoint_left.mpr
        exact fun i h hi => Finset.mem_compl.mp h (Finset.mem_union_left _ hi)) i))

theorem Cut.jump (h : D.Free p q (put I A)) (he : p.1 = q.1)
    (ha : Protect (spinOrder X) Y A) :
    Cut D p q (put I A) (fun t => hold H 0 (t-p.1))
      (fun t => hold H 0 (p.1-t) * put I A) where
  split := by
    intro s hs
    have hh : s = p.1 := le_antisymm (hs.2.trans he.ge) hs.1
    subst s
    simp only [sub_self,hold_zero,one_mul]
    exact ⟨_,rfl,.id,h,trivial⟩
  start := by simp [hold_zero]
  finish := by
    intro i A₀ A₁ B hn
    rw [← he]
    simp only [sub_self,hold_zero,one_mul,Pi.one_apply]
    exact (hn _ ha).symm
  move := by
    intro s _ i A₀ A₁ g B hg _ _
    have hk := (heat_transport H 0 A₀ A₁ p.1 p.1 hg (Commute.zero_left _)).mul_const A
    simpa only [hold,put,Pi.mul_apply,Pi.zero_apply,mul_assoc] using! hk

end Exterior

end Branch
end Record
end Hubbard.Electron

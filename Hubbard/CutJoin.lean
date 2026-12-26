module

public import Hubbard.CutDerivative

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
variable {v u' : ℝ → Sheet I X}

theorem Cut.join (hL : D.Free p q L) (hR : D.Free q w R)
    (hl : Cut D p q L l m) (hr : Cut D q w R v u') :
    Cut D p w (L*R) (cutPrefix q L l v) (cutSuffix q R m u') where
  split := by
    intro s hs
    unfold cutPrefix cutSuffix
    split
    next ht =>
      obtain ⟨a,ha,hh,hg,he⟩ := hl.split s ⟨hs.1,ht⟩
      exact ⟨a,ha,hh,hg.join hR,by rw [he,mul_assoc]⟩
    next ht =>
      obtain ⟨a,ha,hh,hg,he⟩ := hr.split s ⟨le_of_not_ge ht,hs.2⟩
      exact ⟨a,ha,hL.join hh,hg,by rw [he,mul_assoc]⟩
  start := by simp only [cutPrefix,cutSuffix,ite_eq_left hL.time,hl.start,true_and]
  finish := by
    intro i A₀ A₁ A ha
    unfold cutPrefix cutSuffix
    split
    next h =>
      have he := h.antisymm hR.time
      have ht := hl.matching hr i A₀ A₁ ha
      rw [← he] at ht
      rw [Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,ht,
        hr.finish _ _ _ _ ha,mul_assoc]
    next _ =>
      simp only [Pi.mul_apply]
      rw [mul_assoc,mul_assoc,← mul_assoc (v _ _ _),hr.finish _ _ _ _ ha,mul_assoc]
  move := fun _ hs i _ _ _ _ hg hn hk => hl.paste hr hs i _ _ hg hn hk

theorem free_cut (h : D.Free p q L) : ∃ l m, Cut D p q L l m := by
  induction h with
  | wait _ he hf => exact ⟨_,_,.wait he hf⟩
  | event he hg =>
    exact ⟨_,_,.jump (.event he hg) rfl (hg.mono Finset.subset_union_left)⟩
  | pivot => exact ⟨_,_,.jump .pivot rfl D.safe⟩
  | join h g il ir =>
    obtain ⟨l,m,hl⟩ := il
    obtain ⟨v,u',hr⟩ := ir
    exact ⟨_,_,Cut.join h g hl hr⟩

end Exterior

end Branch
end Record
end Hubbard.Electron

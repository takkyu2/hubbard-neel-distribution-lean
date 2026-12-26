module

public import Hubbard.Buffered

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

def Sealed (Λ : Lattice X) (H P : Operator X) (M : Submonoid (I → ℂ))
    (Y : Finset X) (p q : Stamp) (F : I → Operator X) :=
  ∃ L, Ribbon Λ H P M Y p q L ∧ readout L = F

def shift (F : I → Operator X) : I → Operator X := fun i => F i * Γ

def Reached (Λ : Lattice X) (H P : Operator X) (M : Submonoid (I → ℂ))
    (Y : Finset X) (p q : Stamp) (F : I → Operator X) :=
  Sealed Λ H P M Y p q F ∨ Sealed Λ H P M Y p q (shift F)

omit [Fintype I] in
theorem Ribbon.sealed (h : Ribbon Λ H P M Y p q L) :
    Sealed Λ H P M Y p q (readout L) := ⟨L,h,rfl⟩

omit [Fintype I] in
theorem Sealed.reached (h : Sealed Λ H P M Y p q F) :
    Reached Λ H P M Y p q F := Or.inl h

omit [Fintype I] in
theorem Sealed.join (h : Sealed Λ H P M Y p q F) (g : Sealed Λ H P M Y q w G) :
    Sealed Λ H P M Y p w (F*G) := by
  obtain ⟨L,h,rfl⟩ := h
  obtain ⟨R,g,rfl⟩ := g
  exact (h.join g).sealed

omit [Fintype I] in
theorem Sealed.event (he : Entry Λ B 1) (hg : Protect (spinOrder X) Y B) :
    Sealed Λ H P M Y p p (fun _ => B) := (Ribbon.event he hg).sealed

omit [Fintype I] in
theorem Sealed.dress (h : Sealed Λ H P M Y p q F)
    (hh : Commute Γ H) (hp : Commute Γ P) :
    Sealed Λ H P M Y p q (fun i => dressed (F i)) := by
  obtain ⟨L,h,rfl⟩ := h
  induction h with
  | @wait p q ht he F hf =>
    have heq (i : I) : dressed (readout (hold H F (q.1-p.1)) i) =
        readout (hold H F (q.1-p.1)) i := by
      simp only [readout,hold,add_zero]
      exact dressed_eq (global_heat (hh.add_right (global_permitted hf i)) _)
    simp only [heq]
    exact (Ribbon.wait ht he hf).sealed
  | event h hg => exact .event h.dressed hg.dressed
  | pivot =>
    change Sealed _ _ _ _ _ _ _ (fun _ => dressed P)
    rw [dressed_eq hp]
    exact Ribbon.pivot.sealed
  | join _ _ h g =>
    simpa only [readout,Pi.mul_def,dressed_mul] using h.join g

omit [Fintype I] in
theorem Reached.join (h : Reached Λ H P M Y p q F) (g : Reached Λ H P M Y q w G)
    (hh : Commute Γ H) (hp : Commute Γ P) :
    Reached Λ H P M Y p w (F*G) := by
  rcases h with h|h
  · rcases g with g|g
    · exact Or.inl (h.join g)
    right
    convert h.join g using 1
    funext i
    simp only [shift,Pi.mul_apply,mul_assoc]
  rcases g with g|g
  · right
    convert h.join (g.dress hh hp) using 1
    funext i
    simp only [shift,Pi.mul_apply,dressed,← mul_assoc]
    rw [mul_assoc _ Γ Γ,global_square,mul_one]
  left
  convert h.join (g.dress hh hp) using 1
  funext i
  simp only [shift,Pi.mul_apply,dressed,← mul_assoc]
  rw [mul_assoc _ Γ Γ,global_square,mul_one,mul_assoc _ Γ Γ,global_square,mul_one]

omit [Fintype I] in
theorem Reached.unit : Reached Λ H P M Y p p 1 := Ribbon.id.sealed.reached

omit [Fintype I] in
theorem Reached.event (he : Entry Λ B 1) (hg : Distant (spinOrder X) Y B) :
    Reached Λ H P M Y p p (fun _ => B) := by
  rcases hg with hg|hg
  · exact Or.inl (.event he hg)
  exact Or.inr (.event (he.prod (global_entry _)) hg)

theorem Estimate.reached (h : Estimate Λ H P Y p q C) (ha : 0 < a)
    (hz : Room M z a) (hf : Reached Λ H P M Y p q F) :
    ‖average z F‖ ≤ a*C := by
  rcases hf with ⟨L,hL,rfl⟩|⟨L,hL,hf⟩
  · exact h ha hz hL
  have hh := h ha hz hL
  have he : average z (shift F) = average z F * Γ := by
    simp only [average_apply,shift,Finset.sum_mul,Matrix.smul_mul]
  rw [hf,he] at hh
  have heq : average z F = average z F * Γ * Γ := by rw [mul_assoc,global_square,mul_one]
  rw [heq]
  exact (norm_mul_le _ _).trans (by rw [Bound.gate global_gate,mul_one]; exact hh)

end Branch
end Record
end Hubbard.Electron

module

public import Hubbard.Rising

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open scoped ComplexOrder
variable {A B C E F G H J : Channel M}

structure Grid (o : Order M) (A B C E : Channel M) : Prop where
  ab : Rising o A B
  ce : Rising o C E
  ac : Rising o A C
  be : Rising o B E
  rect : ∀ {L R : Channel M}, Good o L → Good o R →
    cost (L*A*R) + cost (L*E*R) ≤ cost (L*B*R) + cost (L*C*R)

variable {o}

theorem Rising.horiz (h : Rising o A B) : Grid o A B A B :=
  ⟨h,h,h.early.idle,h.late.idle,fun _ _ => (add_comm ..).le⟩

theorem Rising.vert (h : Rising o A B) : Grid o A A B B :=
  ⟨h.early.idle,h.late.idle,h,h,fun _ _ => le_rfl⟩

theorem Good.const (h : Good o A) : Grid o A A A A := h.idle.vert

theorem Grid.mul (u : Grid o A B C E) (v : Grid o F G H J) :
    Grid o (A*F) (B*G) (C*H) (E*J) := by
  refine ⟨u.ab.mul v.ab,u.ce.mul v.ce,u.ac.mul v.ac,u.be.mul v.be,fun {L R} hl hr => ?_⟩
  have h₁ := u.rect hl (v.ab.early.mul hr)
  have h₂ := (u.ce.left hl).cross (v.ac.right hr)
  have h₃ := (u.be.left hl).cross (v.ab.right hr)
  have h₄ := v.rect (hl.mul u.be.late) hr
  simp only [mul_assoc] at h₁ h₂ h₃ h₄ ⊢
  linarith

theorem Grid.pow (h : Grid o A B C E) (n : ℕ) :
    Grid o (A^n) (B^n) (C^n) (E^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact (Good.one o).const
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem Grid.cost_le (h : Grid o A B C E) :
    cost A + cost E ≤ cost B + cost C := by
  simpa only [one_mul,mul_one] using h.rect (Good.one o) (Good.one o)

end Transverse
end Hubbard

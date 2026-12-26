module

public import Hubbard.CutView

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

/-- For a cut starting at the right endpoint we use a representative
that agrees there on all matrices. -/
def reverseAt (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (q : Stamp) (L : Sheet I X) (l m : ℝ → Sheet I X) (A₀ A₁ : Operator X) (t : ℝ) :=
  if t = q.1 then D.eval x (U * developed L A₀) V else D.along x U V l m A₀ A₁ t

theorem Cut.back_eq (h : Cut D p q L l m) (x : ℂ) (U V : I × Face → Operator X)
    (A₀ A₁ : Operator X) (s : ℝ) (ha : Near (spinOrder X) Y A) :
    D.reverseAt x U V q L l m A₀ A₁ s A = D.along x U V l m A₀ A₁ s A := by
  rw [reverseAt]
  split
  next he => subst s; exact (h.end_at x U V A₀ A₁ ha).symm
  rfl

theorem Cut.reverse_d (h : Cut D p q L l m) (hs : s ∈ Icc p.1 q.1)
    (hg : HasDerivAt g B s) (hn : Near (spinOrder X) Y (g s))
    (hk : Near (spinOrder X) Y (transport H A₀ A₁ (g s) B))
    (x : ℂ) (U V : I × Face → Operator X) :
    HasDerivAt (fun t => D.reverseAt x U V q L l m A₀ A₁ t (g t))
      (D.reverseAt x U V q L l m A₀ A₁ s (transport H A₀ A₁ (g s) B)) s := by
  rw [h.back_eq _ _ _ _ _ _ hk]
  apply (h.along_d hs hg hn hk x U V).congr_of_eventuallyEq
  by_cases he : s = q.1
  · subst s
    filter_upwards with t
    by_cases ht : t = q.1
    · subst t; exact h.back_eq _ _ _ _ _ _ hn
    simp only [reverseAt,ite_eq_right ht]
  filter_upwards [eventually_ne_nhds he] with t ht
  simp only [reverseAt,ite_eq_right ht]

theorem Cut.left_value (h : Cut D p q L l m) (x : ℂ) (U V : I × Face → Operator X)
    (A₀ A₁ : Operator X) (ha : Near (spinOrder X) Y A) :
    D.reverseAt x U V q L l m A₀ A₁ p.1 A = D.eval x U (developed L A₁ * V) A := by
  rw [h.back_eq _ _ _ _ _ _ ha,h.start_at]

theorem right_value (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (q : Stamp) (L : Sheet I X) (l m : ℝ → Sheet I X) (A₀ A₁ : Operator X) :
    D.reverseAt x U V q L l m A₀ A₁ q.1 = D.eval x (U * developed L A₀) V := by
  simp [reverseAt]

theorem Cut.form (h : Cut D p q L l m) (hs : s ∈ Icc p.1 q.1)
    (hu : D.Piece D.p p U) (hv : D.Piece q D.q V)
    (ha : Admissible (spinOrder X) Y A₀) (hb : Admissible (spinOrder X) Y A₁) :
    ∃ a : Stamp, a.1 = s ∧ D.Piece D.p a (U * developed (l s) A₀) ∧
      D.Piece a D.q (developed (m s) A₁ * V) ∧ L = l s * m s := by
  obtain ⟨a,ha',hl,hm,he⟩ := h.split _ hs
  exact ⟨a,ha',hu.join (piece (develop hl ha)),(piece (develop hm hb)).join hv,he⟩

theorem Cut.unit (h : Cut D p q L l m) (hs : s ∈ Icc p.1 q.1)
    (hu : D.Piece D.p p U) (hv : D.Piece q D.q V)
    (ha : Admissible (spinOrder X) Y A₀) (hb : Admissible (spinOrder X) Y A₁)
    (hx : ‖x‖ ≤ 1) (hc : Spend (spinOrder X) Λ Y d A a) :
    ‖D.along x U V l m A₀ A₁ s A‖ ≤ a := by
  obtain ⟨_,_,h1,h2,_⟩ := h.form hs hu hv ha hb
  exact h1.quota h2 hx hc

end Exterior

end Branch
end Record
end Hubbard.Electron

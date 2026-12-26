module

public import Hubbard.Exterior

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

/-- A representation may be chosen separately on the two measured branches.
Only the unit bound uses this relaxation. -/
def Piece (D : Exterior Λ H Y I) (p q : Stamp) (U : I × Face → Operator X) :=
  ∀ b : Bool, ∃ V, D.Segment p q V ∧ ∀ i, V (i,some b) = U (i,some b)

theorem piece (h : D.Segment p q U) : D.Piece p q U := fun _ => ⟨U,h,fun _ => rfl⟩

theorem Piece.join (hu : D.Piece p q U) (hv : D.Piece q w V) :
    D.Piece p w (U*V) := by
  intro b
  obtain ⟨U',hu,he⟩ := hu b
  obtain ⟨V',hv,hf⟩ := hv b
  exact ⟨_,compose hu hv,fun i => by rw [Pi.mul_apply,he,hf];rfl⟩

theorem Piece.event (h : Entry Λ A 1) (hc : Entry Λ (cc A) 1)
    (hd : Distant (spinOrder X) D.Z A) :
    D.Piece p p (insertAt I A) := by
  intro b
  cases b
  · exact ⟨_,.event hc hd.cc,fun _ => rfl⟩
  exact ⟨_,.event h hd,fun _ => rfl⟩

theorem Piece.patch (h : Patch (spinOrder X) Λ Y A) : D.Piece p p (insertAt I A) :=
  .event (.patch h) (.patch_cc h) (distant_patch h D.apart)

theorem Piece.bound (hu : D.Piece D.p D.q U) (b : Bool) :
    ‖average D.z (fun i => U (i,some b))‖ ≤ D.size := by
  obtain ⟨V,hv,he⟩ := hu b
  simp_rw [← he]
  exact estimate hv _

theorem Piece.top (hu : D.Piece D.p p U) (hv : D.Piece p D.q V)
    (hx : ‖x‖ ≤ 1) (ha : Patch (spinOrder X) Λ Y A) :
    ‖D.eval x U V A‖ ≤ 1 := by
  have h := (hu.join (Piece.patch ha)).join hv
  exact observe_bound hx D.size_pos D.contract (h.bound true) (h.bound false)

theorem Piece.quota (hu : D.Piece D.p p U) (hv : D.Piece p D.q V)
    (hx : ‖x‖ ≤ 1) (ha : Spend (spinOrder X) Λ Y d A a) :
    ‖D.eval x U V A‖ ≤ a := by
  obtain ⟨J,_,T,b,ht,hb,rfl⟩ := ha
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hb)
  obtain ⟨k,_,hk⟩ := ht j
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu.top hv hx hk.patch)

omit [Fintype I] in
theorem insertAt_mul (A B : Operator X) :
    insertAt I (A*B) = insertAt I A * insertAt I B := by
  funext ⟨i,b⟩
  cases b with
  | none => simp [insertAt,imageAt]
  | some b => cases b <;> simp [insertAt,imageAt]

theorem view_congr (h : ∀ b : Bool, ∀ i, U (i,some b) = V (i,some b)) :
    view z x N ℓ U = view z x N ℓ V := by
  rw [view_apply,view_apply]
  simp only [h]

theorem observe_one (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U V : I × Face → Operator X) :
    observe z x N ℓ U V 1 = view z x N ℓ (U*V) := by
  simpa using observe_scalar z x 1 N ℓ U V

theorem move_left (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U V : I × Face → Operator X) (A B : Operator X) :
    observe z x N ℓ (U * insertAt I A) V B = observe z x N ℓ U V (A*B) := by
  rw [observe_apply,observe_apply,insertAt_mul,mul_assoc U (insertAt I A)]

theorem move_right (z : I → ℂ) (x : ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (U V : I × Face → Operator X) (A B : Operator X) :
    observe z x N ℓ U (insertAt I B * V) A = observe z x N ℓ U V (A*B) := by
  rw [observe_apply,observe_apply,insertAt_mul]
  simp only [mul_assoc]

end Exterior

end Branch
end Record
end Hubbard.Electron

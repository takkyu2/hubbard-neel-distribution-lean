module

public import Hubbard.ExteriorPulse
public import Hubbard.MarkedHeat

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
variable {T : ℝ} {W : Operator X →L[ℝ] ℝ}

variable {τ : Timing} {k : ℕ} {f : Stamp} {J : Sheet I X}

def same (D : Exterior Λ H Y I) (U V : I × Face → Operator X) (L : Sheet I X) :=
  (fun i => U (i,none) * L i 0 * V (i,none)) = D.base

/-- At level k a pair of free intervals can still be used, without changing
the no-field branch or the outer budget. -/
def Live (D : Exterior Λ H Y I) (τ : Timing) (k : ℕ)
    (W : Operator X →L[ℝ] ℝ) : Prop :=
  ∃ (x : ℂ) (p a b : Stamp) (U V : I × Face → Operator X) (L R : Sheet I X),
    ‖x‖ ≤ 1 ∧ D.Segment D.p p U ∧ D.Segment b D.q V ∧ D.Free p a L ∧ D.Free a b R ∧
    τ.before k ≤ a.1-p.1 ∧ τ.after k ≤ b.1-a.1 ∧ D.same U V (L*R) ∧
    W = D.eval x (U * developed L 0) (developed R 0 * V)

theorem same.add_field (h : D.same U V (L*R)) (B : Operator X) :
    D.same (U * developed L B) V R := by
  simpa only [same,Pi.mul_apply,developed,imageAt,mul_assoc] using h

theorem same.combine (h : D.same U V (L*R)) (A B : Operator X) :
    (fun i => ((U * developed L A) * (developed R B * V)) (i,none)) = D.base := by
  simpa only [same,Pi.mul_apply,developed,imageAt,mul_assoc] using h

theorem Live.drop (h : D.Live τ (k+1) W) (ht : 0 ≤ τ.wait) (hu : 0 ≤ τ.drift) :
    D.Live τ k W := by
  obtain ⟨x,p,a,b,U,V,L,R,hx,hU,hV,hL,hR,hl,hr,hb,hw⟩ := h
  rw [Timing.before_step] at hl
  rw [Timing.after_step] at hr
  exact ⟨x,p,a,b,U,V,L,R,hx,hU,hV,hL,hR,by linarith,by linarith,hb,hw⟩

theorem Live.unit (h : D.Live τ k W) (ha : Charge.Circuit (spinOrder X) Λ Y d A) :
    ‖W A‖ ≤ 1 := by
  obtain ⟨x,p,a,b,U,V,L,R,hx,hU,hV,hL,hR,_,_,_,rfl⟩ := h
  exact circuit_bound (compose hU (unmarked hL)) (compose (unmarked hR) hV) hx ha

theorem Cut.live_blip (h : Cut D p q L l m) (hs : q.1-u*s ∈ Icc p.1 q.1)
    (hx : ‖x‖ ≤ 1) (hu : D.Segment D.p p U) (hv : D.Segment f D.q V)
    (hj : D.Free q w J) (hr : D.Free w f R) (hl : τ.before k ≤ w.1-q.1)
    (ht : τ.after k ≤ f.1-w.1) (he : D.same U V (L*(J*R)))
    (hb : Admissible (spinOrder X) Y B) (A : Operator X) :
    ∃ W', D.Live τ k W' ∧ D.blip x U
      (developed J 0 * (insertAt I A * (developed R 0 * V))) q L l m B u s 1 = W' A := by
  obtain ⟨a,J₀,J₁,_,h₀,h₁,heq,hv',_⟩ := h.trailing hs
  have hu' := compose (compose hu (unmarked h₀)) (develop h₁ hb)
  rw [heq,mul_assoc] at he
  refine ⟨_,⟨x,q,w,f,_,V,J,R,hx,hu',hv,hj,hr,hl,ht,(he.add_field 0).add_field B,rfl⟩,?_⟩
  rw [blip,hv',eval,observe_one,eval,observe_apply]
  simp only [mul_assoc]

end Exterior

end Branch
end Record
end Hubbard.Electron

module

public import Hubbard.ReadyRight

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

theorem Cut.ready_left (h : Cut D p q L l m) (ht : T ≤ q.1-p.1)
    (hu : D.Piece D.p p U) (hv : D.Piece q D.q V) (hx : ‖x‖ ≤ 1) (hh : Hᴴ = H) :
    Ready Λ H Y T (retro (D.eval x (U * developed L 0) V)) := by
  intro A hA
  let M := insertAt I Aᴴ * V
  let w := D.reverseAt x U M q L l m 0 0
  have hm : D.Piece q D.q M := (Piece.patch hA.adjoint).join hv
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) : q.1-T+s ∈ Icc p.1 q.1 :=
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine ⟨fun t => retro (w (q.1-T+t)),fun B => ?_,?_,?_⟩
  · dsimp only
    rw [sub_add_cancel,retro_apply,retro_apply,Matrix.conjTranspose_mul]
    unfold w M
    rw [right_value,eval,eval,move_right]
  · intro s hs d B a hb
    dsimp only
    rw [retro_apply]
    unfold w
    rw [h.back_eq _ _ _ _ _ _ (Near.spend hb.adjoint)]
    exact h.unit (hi s hs) hu hm (no_penalty ..) (no_penalty ..) hx hb.adjoint
  intro s hs B hn hk
  have hg : HasDerivAt (fun t => w t Bᴴ) (w (q.1-T+s) (bracket H B)ᴴ) (q.1-T+s) := by
    rw [← transport_back hh]
    exact h.reverse_d (hi s hs) (hasDerivAt_const _ _) hn.adjoint
      (by rw [transport_back hh]; exact hk.adjoint) x U M
  simpa only [Function.comp_def,retro_apply,one_smul] using!
    hg.scomp s ((hasDerivAt_id' s).const_add (q.1-T))

end Exterior

end Branch
end Record
end Hubbard.Electron

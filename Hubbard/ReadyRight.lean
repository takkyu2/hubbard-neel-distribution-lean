module

public import Hubbard.CutBack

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

def retro (W : Operator X →L[ℝ] ℝ) := W.comp (starL' ℝ).toContinuousLinearMap

omit [Fintype X] in
theorem retro_apply (W : Operator X →L[ℝ] ℝ) (A : Operator X) : retro W A = W Aᴴ := rfl

/-- A free interval supporting an additional local insertion on its right. -/
def Ready (Λ : Lattice X) (H : Operator X) (Y : Finset X) (T : ℝ)
    (W : Operator X →L[ℝ] ℝ) :=
  ∀ A, Patch (spinOrder X) Λ Y A → ∃ f : ℝ → Operator X →L[ℝ] ℝ,
    (∀ B, f T B = W (A*B)) ∧
    (∀ s ∈ Icc 0 T, ∀ {d B a}, Spend (spinOrder X) Λ Y d B a → ‖f s B‖ ≤ a) ∧
    (∀ s ∈ Icc 0 T, ∀ B, Near (spinOrder X) Y B → Near (spinOrder X) Y (bracket H B) →
      HasDerivAt (fun t => f t B) (f s (bracket H B)) s)

theorem transport_free (H A : Operator X) : transport H 0 0 A 0 = -bracket H A := by
  simp [transport]

theorem transport_back (hh : Hᴴ = H) (A : Operator X) :
    transport H 0 0 Aᴴ 0 = (bracket H A)ᴴ := by
  rw [transport_free,bracket,bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hh,neg_sub]

theorem Cut.ready_right (h : Cut D p q L l m) (ht : T ≤ q.1-p.1)
    (hu : D.Piece D.p p U) (hv : D.Piece q D.q V) (hx : ‖x‖ ≤ 1) :
    Ready Λ H Y T (D.eval x U (developed L 0 * V)) := by
  intro A hA
  let M := U * insertAt I A
  let w := D.along x M V l m 0 0
  have hm : D.Piece D.p p M := hu.join (.patch hA)
  have hi (s : ℝ) (hs : s ∈ Icc 0 T) : p.1+T-s ∈ Icc p.1 q.1 :=
    ⟨by linarith [hs.2],by linarith [hs.1]⟩
  refine ⟨fun t => w (p.1+T-t),fun B => ?_,?_,?_⟩
  · dsimp only
    rw [add_sub_cancel_right]
    unfold w M
    rw [h.start_at,eval,eval,move_left]
  · intro s hs d B a hb
    exact h.unit (hi s hs) hm hv (no_penalty ..) (no_penalty ..) hx hb
  intro s hs B hn hk
  have hg : HasDerivAt (fun t => w t B) (w (p.1+T-s) (-bracket H B)) (p.1+T-s) := by
    rw [← transport_free]
    exact h.along_d (hi s hs) (hasDerivAt_const _ _) hn
      (by rw [transport_free]; exact hk.neg) x M V
  simpa only [Function.comp_def,map_neg,neg_smul,one_smul,neg_neg] using!
    hg.scomp s ((hasDerivAt_id' s).const_sub (p.1+T))

end Exterior

end Branch
end Record
end Hubbard.Electron

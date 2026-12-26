module

public import Hubbard.ExteriorDescend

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

def tiltedAt (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (p : Stamp) (l m : ℝ → Sheet I X) (B : Operator X) (s : ℝ) :=
  D.along x U V l m B 0 (p.1+s)

theorem Cut.tilted_start (h : Cut D p q L l m) (x : ℂ) (U V : I × Face → Operator X)
    (B : Operator X) :
    D.tiltedAt x U V p l m B 0 = D.eval x U (developed L 0 * V) := by
  rw [tiltedAt,add_zero,h.start_at]

theorem Cut.tilted_deriv (h : Cut D p q L l m) (hs : p.1+s ∈ Icc p.1 q.1)
    (y : ℂ) (ha : Near (spinOrder X) Y (y • heat B (t-s)))
    (hk : Near (spinOrder X) Y (bracket H (y • heat B (t-s))))
    (x : ℂ) (U V : I × Face → Operator X) :
    HasDerivAt (fun z => D.tiltedAt x U V p l m B z (y • heat B (t-z)))
      (-(D.tiltedAt x U V p l m B s (bracket H (y • heat B (t-s))))) s := by
  have he (z : ℝ) : p.1+t-(p.1+z) = t-z := by ring
  have ht : transport H B 0 (y • heat B (p.1+t-(p.1+s)))
      (y • (B * heat B (p.1+t-(p.1+s)))) = -bracket H (y • heat B (t-s)) := by
    rw [he,transport,Matrix.mul_smul,mul_zero,add_zero]
    abel
  have hd := h.along_d (g:=fun z => y • heat B (p.1+t-z)) hs
    ((heat_reduce_l B (p.1+t) (p.1+s)).const_smul y)
    (A₀:=B) (A₁:=0) (by rw [he];exact ha) (by rw [ht];exact hk.neg) x U V
  rw [ht] at hd
  simpa only [Function.comp_def,tiltedAt,he,map_neg,one_smul] using!
    hd.scomp s ((hasDerivAt_id' s).const_add p.1)

theorem Cut.tilted_scalar (h : Cut D q w R l m) (hs : q.1+s ∈ Icc q.1 w.1)
    (hx : ‖x‖ ≤ 1) (hu : D.Segment D.p p U) (hv : D.Segment w D.q V)
    (hf : D.Free p q L) (he : D.same U V (L*R))
    (hb : Admissible (spinOrder X) Y B) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ‖D.tiltedAt x (U * developed L 0) V q l m B s (y • 1)‖ ≤ D.gap := by
  obtain ⟨a,_,h₀,h₁,heq⟩ := h.split _ hs
  have hg := he.add_field 0
  rw [heq] at hg
  exact scalar_bound (compose (compose hu (unmarked hf)) (develop h₀ hb))
    (compose (unmarked h₁) hv) (hg.combine B 0) hx hy

theorem Cut.live_tilt (h : Cut D q w R l m) (hs : s ∈ Icc 0 τ.drift)
    (hx : ‖x‖ ≤ 1) (hu : D.Segment D.p p U) (hv : D.Segment w D.q V)
    (hf : D.Free p q L) (he : D.same U V (L*R))
    (hl : τ.before k ≤ q.1-p.1) (hr : τ.after k + τ.drift ≤ w.1-q.1)
    (ht : 0 ≤ τ.after k) :
    ∃ (b : Stamp) (J N : Sheet I X), b.1-q.1 = s ∧ D.Free q b J ∧ D.Free b w N ∧
      (∀ B, D.tiltedAt x (U * developed L 0) V q l m B s =
        D.eval x (U * developed L 0 * developed J B) (developed N 0 * V)) ∧
      D.Live τ k (D.eval x (U * developed L 0 * developed J 0) (developed N 0 * V)) := by
  obtain ⟨b,hb,h₁,h₂,heq⟩ := h.split (q.1+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  refine ⟨b,_,_,by linarith,h₁,h₂,fun _ => rfl,x,p,b,w,U,V,_,_,hx,hu,hv,hf.join h₁,h₂,
    by linarith [hs.1],by linarith [hs.2],?_,?_⟩
  · rw [mul_assoc,← heq]
    exact he
  rw [developed_mul,mul_assoc U]

end Exterior

end Branch
end Record
end Hubbard.Electron

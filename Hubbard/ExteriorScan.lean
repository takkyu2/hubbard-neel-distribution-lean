module

public import Hubbard.ExteriorMask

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

def scan (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (p : Stamp) (l m : ℝ → Sheet I X) (u : ℝ) (t : ℝ) :=
  D.along x U V l m 0 0 (p.1+u*t)

theorem Cut.scan_start (h : Cut D p q L l m) (x : ℂ) (U V : I × Face → Operator X)
    (u : ℝ) : D.scan x U V p l m u 0 = D.eval x U (developed L 0 * V) := by
  rw [scan,mul_zero,add_zero,h.start_at]

theorem Cut.scan_deriv (h : Cut D p q L l m) (hs : p.1+u*s ∈ Icc p.1 q.1)
    (ha : Near (spinOrder X) Y A) (hk : Near (spinOrder X) Y (bracket H A))
    (hh : Hᴴ = H) (x : ℂ) (U V : I × Face → Operator X) :
    HasDerivAt (fun t => retro (D.scan x U V p l m u t) A)
      (retro (D.scan x U V p l m u s) (u • bracket H A)) s := by
  have hd := h.along_d hs (hasDerivAt_const _ _) ha.adjoint
    (A₀:=0) (A₁:=0) (by rw [transport_back hh];exact hk.adjoint) x U V
  rw [transport_back hh] at hd
  rw [map_smul]
  simpa only [Function.comp_def,scan,retro_apply,mul_one] using!
    hd.scomp s (((hasDerivAt_id' s).const_mul u).const_add p.1)

theorem shift_inside (hs : s ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) (hd : T+u ≤ q.1-p.1) :
    p.1 ≤ p.1+u*s ∧ T ≤ q.1-(p.1+u*s) :=
  ⟨le_add_of_nonneg_right (mul_nonneg hu hs.1),
    by linarith [mul_le_of_le_one_right hu hs.2]⟩

theorem Cut.scan_ready (h : Cut D p q L l m) (hs : s ∈ Icc (0:ℝ) 1)
    (hT : 0 ≤ T) (ht : 0 ≤ u) (hr : T+u ≤ q.1-p.1)
    (hf : D.Free w p R) (hl : T ≤ p.1-w.1)
    (hu : D.Piece D.p w U) (hv : D.Piece q D.q V)
    (hh : Hᴴ = H) (hx : ‖x‖ ≤ 1) :
    Ready Λ H Y T (D.scan x (U * developed R 0) V p l m u s) ∧
    Ready Λ H Y T (retro (D.scan x (U * developed R 0) V p l m u s)) := by
  obtain ⟨hi,hj⟩ := shift_inside hs ht hr
  obtain ⟨f,he,h₀,h₁,_⟩ := h.split _ ⟨hi,by linarith⟩
  obtain ⟨_,_,hc⟩ := free_cut (hf.join h₀)
  obtain ⟨_,_,hg⟩ := free_cut h₁
  simp only [scan,along,mul_assoc U,← developed_mul]
  exact ⟨hg.ready_right (by linarith) (hu.join (piece (unmarked (hf.join h₀)))) hv hx,
    hc.ready_left (by linarith) hu ((piece (unmarked h₁)).join hv) hx hh⟩

end Exterior

end Branch
end Record
end Hubbard.Electron

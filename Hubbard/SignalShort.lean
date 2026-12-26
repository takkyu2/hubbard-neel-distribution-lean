module

public import Hubbard.ShortMask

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

open Cube.Polynomial
variable {δ θ ξ α η : ℝ} {k m n : ℕ}

omit [Fintype I] in
theorem ShortSum.sum {f : I → Operator X} {b : I → ℝ}
    (h : ∀ i, ShortSum Λ Y d (f i) (b i)) (S : Finset I) :
    ShortSum Λ Y d (∑ i ∈ S, f i) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem short_entry {v : Signal.Entry X} (hθ : 0 ≤ θ)
    (h : Signal.Entry.Within Λ Y k d θ ξ v) :
    ShortSum Λ Y d (Complex.I • v.toOp (spinOrder X)) (v.volume * Real.exp (θ*ξ)) := by
  have he := MaskCost.special (spinOrder X) (l:=v.extras) (Y:=Y) fun i hi => (h.sites i hi).1
  have ho := MaskCost.long (spinOrder X) (l:=v.ordinary) (Y:=Y)
    (fun i hi => (h.sites' i hi).1) h.fine.2
  have hf := he.mul (ho.mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.total hθ)))
  have ht : v.hops ≤ d := by have := h.length;omega
  exact hf.component h.path ht (Signal.cc_polynomial
    (Cube.Polynomial.expand _ h.sites h.sites')) v.im

theorem short_family (hθ : 0 ≤ θ) (h : Signal.Family Λ Y k d θ ξ a A) :
    ShortSum Λ Y d (Complex.I • A) (a * Real.exp (θ*ξ)) ∧ IsSelfAdjoint (Complex.I • A) := by
  obtain ⟨J,_,v,c,hv,hc,rfl⟩ := h
  constructor
  · have hs := ShortSum.sum (fun i => (short_entry hθ (hv i)).scale (c i)) Finset.univ
    simp only [← mul_assoc,← Finset.sum_mul,← Complex.coe_smul,smul_comm (↑(c _):ℂ) Complex.I] at hs
    rw [Finset.smul_sum]
    exact hs.raise (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
  have hw (i) : Signal.CurrentOn (spinOrder X) Y ((v i).toOp (spinOrder X)) :=
    Signal.CurrentOn.of_family (Cube.FamilyCost.attach (hv i).path (v i).im
      (Cube.Polynomial.expand (spinOrder X) (hv i).sites (hv i).sites') le_rfl)
  have hs := (Signal.CurrentOn.sum hw c).skew
  change (Complex.I • _)ᴴ = _
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,hs,neg_smul,smul_neg,neg_neg]

end Exterior

end Branch
end Record
end Hubbard.Electron

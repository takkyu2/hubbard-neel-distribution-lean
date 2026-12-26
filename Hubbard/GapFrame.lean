module

public import Hubbard.ExteriorCurrent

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

/-- The unpaired real functional, with one slot between two free sheets. -/
def atGap (z : I → ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ) (L R : Sheet I X) :
    Operator X →L[ℝ] ℝ :=
  N⁻¹ • ℓ.comp (((average z).comp
    (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.mulLeftRight ℂ _ (L i 0)
      (R i 0)))).restrictScalars ℝ)

theorem atGap_apply (z : I → ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ) (L R : Sheet I X)
    (A : Operator X) :
    atGap z N ℓ L R A = ℓ (average z (readout (L * put I A * R))) / N := by
  rw [div_eq_inv_mul]
  rfl

def part (x : ℂ) (A : Operator X) := (Complex.I/2) • (x • A + conj x • cc A)

theorem atGap_part (z : I → ℂ) (N : ℝ) (ℓ : Operator X →L[ℝ] ℝ)
    (L R : Sheet I X) (x : ℂ) (A : Operator X) :
    atGap z N ℓ L R (part x A) =
      observe z x N ℓ (developed L 0) (developed R 0) A := by
  rw [atGap_apply,observe_eval,developed_zero,developed_zero,← map_smul,← map_smul,
    ← map_add,← map_smul]
  congr 3
  funext i
  simp only [readout,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,put,part,
    Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul]

structure FrameAt (D : Exterior Λ H Y I) (τ : Timing) (L R : Sheet I X) : Prop where
  left : D.Free D.p prior L
  right : D.Free prior D.q R
  before : τ.before (3*τ.depth) ≤ prior.1-D.p.1
  after : τ.after (3*τ.depth) ≤ D.q.1-prior.1
  base : readout (L*R) = D.base

theorem FrameAt.live (h : FrameAt D τ L R) (hx : ‖x‖ ≤ 1) :
    D.Live τ (3*τ.depth) (D.eval x (developed L 0) (developed R 0)) := by
  refine ⟨x,D.p,prior,D.q,1,1,L,R,hx,.unit,.unit,h.left,h.right,
    h.before,h.after,?_,by rw [one_mul,mul_one]⟩
  simpa only [same,readout,Pi.one_apply,one_mul,mul_one] using! h.base

theorem FrameAt.identity (h : FrameAt D τ L R) :
    atGap D.z D.size D.ℓ L R 1 = D.value := by
  rw [atGap_apply,show put I (1 : Operator X) = 1 by rfl,mul_one,h.base,value]

theorem FrameAt.one (h : FrameAt D τ L R) (he : Entry Λ A 1)
    (hz : Protect (spinOrder X) D.Z A) :
    ‖atGap D.z D.size D.ℓ L R A‖ ≤ 1 := by
  have hl := h.left.shrink (Finset.subset_union_right)
  have hr := h.right.shrink (Finset.subset_union_right)
  have hp := D.previous D.ha D.weight ((hl.join (.event he hz)).join hr)
  rw [atGap_apply,norm_div,Real.norm_of_nonneg D.size_pos.le,div_le_iff₀ D.size_pos,one_mul]
  exact (D.contract _).trans hp

theorem FrameAt.price (h : FrameAt D τ L R) (he : Entry Λ A b) (hb : 0 < b)
    (hz : Protect (spinOrder X) D.Z A) :
    ‖atGap D.z D.size D.ℓ L R A‖ ≤ b := by
  have h₁ : Entry Λ (b⁻¹ • A) 1 := by
    simpa only [abs_of_pos (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne'] using he.rsmul b⁻¹
  have hh := h.one h₁ (fun i hi s k => (hz i hi s k).smul_left _)
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hb).le,inv_mul_le_iff₀ hb,
    mul_one] at hh
  exact hh

end Exterior

end Branch
end Record
end Hubbard.Electron

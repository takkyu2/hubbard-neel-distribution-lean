module

public import Hubbard.ShortExp
public import Hubbard.Pressure
public import Mathlib.Analysis.Normed.Module.HahnBanach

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

/-- Input for adding an exponential at a single site cluster. -/
def PricedSlot (Λ : Lattice X) (H : Operator X) (Y : Finset X) (τ : Timing)
    (A : Operator X) (t b : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] {D : Exterior Λ H Y I} {L R : Sheet I X},
    FrameAt D τ L R → atGap D.z D.size D.ℓ L R A ≤ b * (D.gap + t)

theorem contract_attain (A : Operator X) :
    ∃ ℓ : Operator X →L[ℝ] ℝ, (∀ B, ‖ℓ B‖ ≤ ‖B‖) ∧ ℓ A = ‖A‖ := by
  obtain ⟨ℓ,hn,he⟩ := exists_dual_vector' ℝ A
  exact ⟨ℓ,fun B => (ℓ.le_opNorm B).trans_eq (by rw [hn,one_mul]),by simpa using he⟩

theorem add_slot (h : Estimate Λ H P Z p q C) (hc : 0 < C)
    (hp : p.2 = false) (hq : q.2 = true)
    (hl : τ.before (3*τ.depth) ≤ prior.1-p.1) (hr : τ.after (3*τ.depth) ≤ q.1-prior.1)
    (hd : Disjoint Y Z) (hsafe : Protect (spinOrder X) Y P)
    (hH : Commute Γ H) (hP : Commute Γ P) (hreal : cc H = H)
    (he : Entry Λ A b) (hz : Protect (spinOrder X) Z A) (hb : 1 ≤ b)
    (ht : 0 < t) (hw : t*b ≤ 1) (hA : PricedSlot Λ H Y τ A t b) :
    Estimate Λ H (exp (t • A) * P) (Y ∪ Z) p q (C * Real.exp (3*(t*b)^2)) := by
  intro I _ M z a L ha hroom hL
  obtain ⟨U,V,hu,hv,rfl⟩ := hL.open_at hp hq
  obtain ⟨ℓ,hc',heq⟩ := contract_attain
    (average z (readout (U * put I (exp (t • A)) * V)))
  have hg := h ha hroom ((hu.join hv).shrink Finset.subset_union_right)
  let D : Exterior Λ H Y I := ⟨Z,hd,P,hsafe,hH,hP,hreal,M,z,a,hroom,ha,C,hc,p,q,
    h,readout (U*V),hg,ℓ,hc',t*b,mul_pos ht (zero_lt_one.trans_le hb)⟩
  have hf : FrameAt D τ U V := ⟨hu,hv,hl,hr,rfl⟩
  have hx := hf.exponential he hz hb ht rfl hw (hA hf)
  rw [atGap_apply,div_le_iff₀ D.size_pos] at hx
  rw [← heq,← mul_assoc,mul_comm (a*C)]
  exact hx

/-- Data on a single cluster. The coefficient price b is common to a
separated family. The density operator is not fixed in this definition. -/
structure Cluster (Λ : Lattice X) (H : Operator X) (τ : Timing) (t b : ℝ)
    (Y : Finset X) (A : Operator X) : Prop where
  localOp : Near (spinOrder X) Y A
  shield : ∀ {Z : Finset X}, Disjoint Y Z → Protect (spinOrder X) Z A
  sign : Commute (globalSign X) A
  cost : Entry Λ A b
  price : PricedSlot Λ H Y τ A t b

end Exterior

end Branch
end Record
end Hubbard.Electron

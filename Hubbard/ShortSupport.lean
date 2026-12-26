module

public import Hubbard.ShortEntry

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

theorem masks_commute (h : Charge.Mask.Product Y A) (g : Charge.Mask.Product Z B) :
    Commute A B := by
  induction h with
  | constant z _ => exact (Commute.one_left _).smul_left _
  | mul _ _ ih ig => exact ih.mul_left ig
  | @site i hi f hf =>
    induction g with
    | constant z _ => exact (Commute.one_right _).smul_right _
    | @site j hj v hv => exact site_comm _ _ _ _
    | mul _ _ ih ig => exact ih.mul_right ig

theorem twist_commute (ha : ∀ i ∈ Y, ∀ s t, Commute A (bilinear o i s i t))
    (hi : i ∈ Y) (hj : j ∈ Y) :
    Commute A (Current.twist o i j) :=
  ((ha i hi true false).mul_right (ha j hj false true)).sub_right
    ((ha j hj true false).mul_right (ha i hi false true))

theorem ShortSum.commutes (h : ShortSum Λ Y d A a)
    (hm : ∀ C, Charge.Mask.Product Y C → Commute B C)
    (hi : ∀ i ∈ Y, ∀ s t, Commute B (bilinear (spinOrder X) i s i t)) :
    Commute B A := by
  induction h with
  | @word n i j U V x hx hw hn hu hv =>
    obtain ⟨h₀,h₁,_⟩ := Current.ends Λ hw
    have hc := twist_commute hi h₀ h₁
    rw [part,map_mul,map_mul,cc_twist]
    exact ((((hm U hu).mul_right hc |>.mul_right (hm V hv)).smul_right _).add_right
      ((((hm _ (conjugate_mask hu)).mul_right hc).mul_right
        (hm _ (conjugate_mask hv))).smul_right _)).smul_right _
  | zero => exact Commute.zero_right _
  | add _ _ ih ig => exact ih.add_right ig
  | scale _ r ih => exact ih.smul_right _
  | raise _ _ ih => exact ih
  | limit _ ht _ ih =>
    exact tendsto_nhds_unique_of_eventuallyEq (ht.const_mul B) (ht.mul_const B)
      (Eventually.of_forall fun n => (ih n).eq)

theorem ShortSum.sign (h : ShortSum Λ Y d A a) : Commute Γ A :=
  h.commutes (fun _ hg => masks_commute (product_mask _) hg) (fun _ _ _ _ => global_bil ..)

theorem ShortSum.protect (h : ShortSum Λ Y d A a) (hd : Disjoint Y Z) :
    Protect (spinOrder X) Z A := by
  intro k hk s v
  apply Commute.symm
  refine h.commutes (fun _ hg => (mask_far hg hd k hk s v).symm) ?_
  intro i hi s' v'
  have hn := Finset.disjoint_left.mp hd hi
  exact (bil_far (spinOrder X) hn hn s' v' k hk s v).symm

theorem ShortSum.near (h : ShortSum Λ Y d A a) : Near (spinOrder X) Y A :=
  fun _ hb => h.commutes (fun _ hg => hb.mask hg) (fun _ hi _ _ => hb.bil hi hi _ _)

end Exterior

end Branch
end Record
end Hubbard.Electron

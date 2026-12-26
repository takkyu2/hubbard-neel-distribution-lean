module

public import Hubbard.EntryCost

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

def siteValue (i : X) (u : Bool → ℂ) : Op X := Matrix.diagonal fun σ => u (σ i)

theorem leg_value (i : X) (u v : Bool → ℂ) :
    twoLeg (siteValue i u) (siteValue i v) = atSite i (fun a b => u a * conj (v b)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [twoLeg_apply]
  ext σ τ : 1
  simp only [siteValue,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,
    coeff_apply,Charge.Mask.action,Pi.star_apply,Complex.star_def]
  change u (σ i) * ψ (duo σ τ) * conj (v (τ i)) =
    u (σ i) * conj (v (τ i)) * ψ (duo σ τ)
  ring

theorem cp_value (i : X) {u : Bool → ℂ} (hu : ∀ b, ‖u b‖ ≤ 1) : ‖cp (siteValue i u)‖ ≤ 1 := by
  rw [← twoLeg_self,leg_value]
  exact site_norm _ (Contract.split u _ hu (fun b => by simpa using hu b))

theorem up_number (o : Ordering X) (i : X) (u : Bool → ℂ) :
    atSite i (fun a _ => u a) = (u true) • n o i true + (u false) • (1-n o i true) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [Charge.Mask.action,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    n_eq,number_action,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  cases σ (i,true) <;> simp

theorem down_number (o : Ordering X) (i : X) (u : Bool → ℂ) :
    atSite i (fun _ b => u b) = (u true) • n o i false + (u false) • (1-n o i false) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [Charge.Mask.action,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    n_eq,number_action,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  cases σ (i,false) <;> simp

theorem act_site (Λ : Lattice X) (i : X) (u v : Bool → ℂ) :
    act (shiba Λ (spinOrder X)) (atSite i (fun a b => u a * v b)) =
      atSite i (fun a b => u a * v (!b)) := by
  rw [← site_mul i (fun a _ => u a) (fun _ b => v b),
    ← site_mul i (fun a _ => u a) (fun _ b => v (!b)),(shiba_gate ..).act_mul,
    up_number (spinOrder X),down_number (spinOrder X),down_number (spinOrder X)]
  simp only [act_add,act_smul,act_sub,(shiba_gate ..).one,shiba_n_up,shiba_n_dn,
    sub_sub_cancel,Bool.not_true,Bool.not_false]
  rw [add_comm (v true • _)]

theorem Entry.at_site (Λ : Lattice X) (i : X) {f : Charge.Mask.Table} (hf : Contract f) :
    Entry Λ (atSite i f) 1 := by
  induction hf with
  | split u v hu hv =>
    have ht (b : Bool) : ‖conj (v (!b))‖ ≤ 1 := by simpa using hv (!b)
    refine .of_pair (cp_value i hu) (cp_value i ht) ?_
    rw [leg_value,act_site]
    simp
  | @mix f g _ _ t ht ih ig =>
    have he : atSite i (fun a b => t • f a b + (1-t) • g a b) =
        t • atSite i f + (1-t) • atSite i g := by
      ext σ τ : 1
      by_cases h : σ = τ <;> simp [atSite,h]
    rw [he]
    exact ih.mix ig t ht

theorem Entry.mask (Λ : Lattice X) (h : Charge.Mask.Product Y A) : Entry Λ A 1 := by
  induction h with
  | constant z hz => exact (Entry.one.smul z).mono (by simpa using hz)
  | site _ _ hf => exact Entry.at_site Λ _ hf
  | mul _ _ ih ig => exact ih.prod ig

end Branch
end Record
end Hubbard.Electron

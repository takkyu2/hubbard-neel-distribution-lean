module

public import Hubbard.Relay

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
namespace Mask
abbrev Table := Bool → Bool → ℂ

inductive Contract : Table → Prop
  | split (u v : Bool → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    Contract (fun a b => u a * v b)
  | mix {f g} (hf : Contract f) (hg : Contract g)
      (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    Contract (fun a b => t • f a b + (1-t) • g a b)

variable {f g : Table}

theorem Contract.bound (h : Contract f) (a b : Bool) : ‖f a b‖ ≤ 1 := by
  induction h with
  | split u v hu hv =>
    rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)).trans ((one_mul _).trans_le (hv _))
  | mix _ _ t ht ih ig =>
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (add_le_add (mul_le_of_le_one_right ht.1 ih)
      (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) ig)).trans_eq (by ring)

theorem Contract.pull (h : Contract f) (u v : Bool → Bool) :
    Contract (fun a b => f (u a) (v b)) := by
  induction h with
  | split x y hx hy => exact .split (x ∘ u) (y ∘ v) (fun _ => hx _) (fun _ => hy _)
  | mix _ _ t ht ih ig => exact ih.mix ig t ht

def atSite (i : X) (f : Table) : Operator X :=
  Matrix.diagonal fun σ => f (σ (i,true)) (σ (i,false))

theorem action (i : X) (f : Table) (ψ : Ket X) (σ : Config (Mode X)) :
    (atSite i f *ᵥ ψ) σ = f (σ (i,true)) (σ (i,false)) * ψ σ := by
  simp [atSite,Matrix.mulVec_diagonal]



theorem Contract.up {v : Bool → ℂ} (hv : ∀ b, ‖v b‖ ≤ 1) :
    Contract (fun a _ => v a) := by
  simpa using Contract.split v (fun _ => 1) hv (by simp)

theorem Contract.down {v : Bool → ℂ} (hv : ∀ b, ‖v b‖ ≤ 1) :
    Contract (fun _ b => v b) := by
  simpa using Contract.split (fun _ => 1) v (by simp) hv

theorem Contract.prod (hf : Contract f) (hg : Contract g) :
    Contract (fun a b => f a b * g a b) := by
  induction hf with
  | split u v hu hv =>
    induction hg with
    | split x y hx hy =>
      have hh (u v : Bool → ℂ) (hu : ∀ b, ‖u b‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) (b) :
          ‖u b * v b‖ ≤ 1 := by
        rw [norm_mul];exact (mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)).trans ((one_mul _).trans_le (hv _))
      simp_rw [mul_mul_mul_comm (u _) (v _) (x _) (y _)]
      exact Contract.split (fun a => u a*x a) (fun b => v b*y b) (hh _ _ hu hx) (hh _ _ hv hy)
    | mix _ _ t ht ih ig =>
      simp only [mul_add,mul_smul_comm]
      exact ih.mix ig t ht
  | mix _ _ t ht ih ig =>
    simp only [add_mul,smul_mul_assoc]
    exact ih.mix ig t ht



theorem site_norm (i : X) (hf : Contract f) : ‖atSite i f‖ ≤ 1 := by
  rw [atSite,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => hf.bound _ _

theorem site_mul (i : X) (f g : Table) :
    atSite i f * atSite i g = atSite i (fun a b => f a b * g a b) := by
  rw [atSite,atSite,Matrix.diagonal_mul_diagonal];rfl

theorem site_comm (i j : X) (f g : Table) : Commute (atSite i f) (atSite j g) := by
  rw [Commute,SemiconjBy,atSite,atSite,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp_rw [mul_comm (f _ _)]

theorem site_one (i : X) : atSite i (fun _ _ => 1) = 1 := by simp [atSite]

theorem site_aligned (i : X) (f : Table) : Aligned (atSite i f) := by
  intro j
  rw [Commute,SemiconjBy,atSite,bad,read,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp_rw [mul_comm _ (f _ _)]


end Mask
end Charge
end Hubbard.Electron

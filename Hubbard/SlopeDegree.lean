module

public import Hubbard.ExponentialCaps

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
variable {X ι : Type} {I : Finset ι} {G : Electron.Lattice X} {Y : ι → Finset X}
   {S S' : Finset X} {f g : Space X → ℝ} {s : ι → Space X → ℝ}

def Degree (I : Finset ι) (Y : ι → Finset X) (C : ℝ) :=
  ∀ i, ((I.filter fun j => i ∈ Y j).card:ℝ) ≤ C

theorem Degree.subset {J : Finset ι} (h : Degree I Y C) (hj : J ⊆ I) : Degree J Y C :=
  fun i => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hj))) (h i)

theorem expand (h : Slope G S f a) (hS : S ⊆ S') (ha : 0 ≤ a) (hb : a ≤ b) :
    Slope G S' f b := by
  intro i d r r' hr
  apply (h i d r r' hr).trans
  split
  · next hi => rwa [ite_eq_left (hS hi)]
  split
  · exact ha.trans hb
  exact le_rfl

theorem Degree.slope (h : Degree I Y C) (hS : ∀ j ∈ I, Y j ⊆ S)
    (hs : ∀ j ∈ I, Slope G (Y j) (s j) b) (hb : 0 ≤ b) :
    Slope G S (fun r => ∑ j ∈ I, s j r) (C*b) := by
  intro i d r r' hr
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun j hj => hs j hj i d r r' hr).trans
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h i) hb
  rw [ite_eq_right hi]
  exact (sum_eq_zero fun j hj => ite_eq_right (fun h' => hi (hS j hj h'))).le

theorem slope_diff (hf : Slope G S f a) (hg : Slope G S g b) :
    Slope G S (fun r => f r - g r) (a+b) := by
  intro i d r r' hr
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  exact (add_le_add (hf i d r r' hr) (hg i d r r' hr)).trans_eq (by split <;> simp)

theorem slope_mul (hf : Slope G S f b) (ha : 0 ≤ a) : Slope G S (fun r => a * f r) (a*b) := by
  intro i d r r' hr
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (hf i d r r' hr) ha).trans_eq (by split <;> simp)

end Hubbard.Cascade

module

public import Hubbard.ExcessTail

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
open Counts
variable {Ω ι : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure ν] {I : Finset ι} {E : ι → Set Ω} {P : Finset ι → Prop}
    {m n d₀ : ℕ}
variable {κ : Type} {J : Finset κ} {U : κ → Finset ι} {h : ℕ}


structure Incidences (I : Finset ι) (J : Finset κ) (U : κ → Finset ι) (b : ℝ) : Prop where
  inside : ∀ j ∈ J, U j ⊆ I
  direct : ∀ j ∈ J, ((U j).card:ℝ) ≤ exp b
  reverse : ∀ i ∈ I, ((J.filter (fun j => i ∈ U j)).card:ℝ) ≤ exp b

theorem Incidences.restrict (u : Incidences I J U b) {K : Finset κ} (h : K ⊆ J) :
    Incidences I K U b :=
  ⟨fun j hj => u.inside j (h hj),fun j hj => u.direct j (h hj),fun i hi =>
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h))).trans (u.reverse i hi)⟩

theorem Incidences.pack (u : Incidences I J U b) :
    Packable J (fun A => (A : Set κ).PairwiseDisjoint U) ⌈1+exp b*exp b⌉₊ := by
  let B i := J.filter (fun j => i ∈ U j)
  let R (j l : κ) := Disjoint (U j) (U l)
  let _ : Std.Symm R := ⟨fun _ _ h => Disjoint.symm h⟩
  apply packable (R:=R) (B:=fun j => insert j ((U j).biUnion B)) _
    (Nat.one_le_ceil_iff.mpr (by positivity))
  · intro j _ l hl' hl
    rw [mem_insert,mem_biUnion] at hl
    refine ⟨fun e => hl (.inl e),disjoint_left.mpr ?_⟩
    intro i hi hj
    exact hl (.inr ⟨i,hj,mem_filter.mpr ⟨hl',hi⟩⟩)
  intro j hj
  apply (Nat.cast_le (α:=ℝ)).mp
  refine (Nat.cast_le.mpr (card_insert_le ..)).trans (le_trans ?_ (Nat.le_ceil _))
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add le_rfl ((crowd_card (U:=B) (fun i hi =>
    u.reverse i (u.inside j hj hi))).trans
      (mul_le_mul_of_nonneg_right (u.direct j hj) (exp_pos b).le))



theorem bounded_pack (hb : Huge b) : (↑⌈1+exp b*exp b⌉₊:ℝ) ≤ exp (4*b) := by
  have : 1000000 ≤ b := hb
  have h₁ : 3 ≤ exp (2*b) := by linarith [add_one_le_exp (2*b)]
  have h₂ : exp b*exp b = exp (2*b) := by rw [← exp_add,two_mul]
  rw [show 4*b = 2*b+2*b by ring,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1+exp b*exp b)
  linarith


end Hubbard.Cascade

module

public import Hubbard.ExponentialCaps
public import Hubbard.CountMean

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

theorem tilted_count (h : Tail μ I E P n a) (hp : Packable I P d₀)
    (he : ∀ j ∈ I, MeasurableSet (E j)) (hd : Bias.Dominated μ ν c) (hm : n ≤ m)
    (hi : (I.card:ℝ) ≤ m*exp b) (ha : 2*(b+1) ≤ a) (hc : 2*(b+c) ≤ m*a) :
    ∑ j ∈ I, ν.real (E j) ≤ (m:ℝ)*(d₀+1) := by
  rw [← count_integral ν he,mul_add,mul_one]
  apply (h.mean hp hm hi he hd).trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right hi (exp_pos (c-m*(a-b-1))).le).trans
  rw [mul_assoc,← exp_add]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  rw [exp_le_one_iff]
  linarith only [hc,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg m)]

theorem weighted_count (hx : Huge x) (hk : 0 ≤ k) (h : Tail μ I E P n a)
    (hp : Packable I P d₀) (he : ∀ j ∈ I, MeasurableSet (E j)) (hd : Bias.Dominated μ ν c)
    (hm : n ≤ m) (hi : (I.card:ℝ) ≤ m*exp b) (ha : 2*(b+1) ≤ a) (hc : 2*(b+c) ≤ m*a)
    (hw : 0 ≤ W) (hu : W*m ≤ 2*(k*powR x (81/100))) (hb : (d₀:ℝ) ≤ powR x (1/10000)) :
    Bulk x k (W * ∑ j ∈ I, ν.real (E j)) (8103/10000) := by
  apply le_trans (mul_le_mul_of_nonneg_left (tilted_count h hp he hd hm hi ha hc) hw)
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
  have hq : Cap x (d₀:ℝ) (1/10000) := ⟨Nat.cast_nonneg _,hb⟩
  have hr := hq.add (hx.num (y:=1) (by norm_num) (by norm_num)) hx le_rfl le_rfl
  have ht : Bulk x k (k*powR x (81/100)) (81/100) := le_rfl
  exact ((ht.left (hx.num (y:=2) (by norm_num) (by norm_num)) hk).mul hr hk).relax hx.nn hk
    (by norm_num)

end Hubbard.Cascade

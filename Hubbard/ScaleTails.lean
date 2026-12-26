module

public import Hubbard.ScaleQuota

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

def ScaleTail (μ : Measure Ω) (I : Finset ι) (E : ι → Set Ω) (x k y : ℝ) : Prop :=
  y ≤ 94/100*x ∧ 2*(3*x+1) ≤ powR y (8/10) ∧ Bulk x k I.card 3 ∧
    (∀ i ∈ I, MeasurableSet (E i)) ∧
    ∃ (P : Finset ι → Prop) (d : ℕ), Packable I P d ∧ (d:ℝ) ≤ powR x (1/10000) ∧
      Tail μ I E P (quotaN x k y) (powR y (8/10))

theorem ScaleTail.mean (h : ScaleTail μ I E x k y) (hx : Huge x) (hk : 1 ≤ k)
    (hd : Bias.Dominated μ ν (tiltCap x k)) :
    Bulk x k (powR y (81/100) * ∑ j ∈ I, ν.real (E j)) (8103/10000) := by
  obtain ⟨hy,hl,hi,he,P,d,hp,hb,ht⟩ := h
  exact intermediate hx hk hy le_rfl hl hi ht hp he hd le_rfl hb

theorem Bulk.sum {κ : Type} {T : Finset κ} {f : κ → ℝ} (hk : 0 ≤ k)
    (hf : ∀ j ∈ T, Bulk x k (f j) a) (hT : (T.card:ℝ) ≤ powR x b) :
    Bulk x k (∑ j ∈ T, f j) (a+b) := by
  have hs := sum_le_card_nsmul T f (k*powR x a) hf
  rw [nsmul_eq_mul,mul_comm] at hs
  exact hs.trans (show k * powR x a * T.card ≤ _ from
    Bulk.mul (y:=k*powR x a) le_rfl ⟨Nat.cast_nonneg _,hT⟩ hk)

theorem scale_sum {κ : Type} [DecidableEq κ] {T : Finset κ} {g : ι → κ} {p : κ → ℝ}
    (hx : Huge x) (hk : 1 ≤ k) (hd : Bias.Dominated μ ν (tiltCap x k))
    (ht : (T.card:ℝ) ≤ powR x (1/10000)) (hg : ∀ i ∈ I, g i ∈ T)
    (hc : ∀ j ∈ T, ScaleTail μ (I.filter (fun i => g i = j)) E x k (p j)) :
    Bulk x k (∑ i ∈ I, powR (p (g i)) (81/100) * ν.real (E i)) (8105/10000) := by
  rw [← sum_fiberwise_of_maps_to hg]
  have hk₀ := zero_le_one.trans hk
  apply Bulk.relax (a:=8103/10000+1/10000) _ hx.nn hk₀ (by norm_num)
  apply Bulk.sum hk₀ _ ht
  intro j hj
  have hs := (hc j hj).mean hx hk hd
  rw [mul_sum] at hs
  exact (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]).le.trans hs

end Hubbard.Cascade

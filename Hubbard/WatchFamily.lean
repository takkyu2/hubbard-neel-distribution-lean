module

public import Hubbard.LimitedCounts
public import Hubbard.LocalWatch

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
variable {w : ℝ}

variable {σ : Type} {R T : Finset σ} {B D : κ → Set Ω} {H : σ → κ → Set Ω}
namespace Watch
variable {S : σ → Watch Ω κ}



def spoiled (S : σ → Watch Ω κ) (R : Finset σ) :=
  anyAt R (fun s => (S s).poor)

def exceptional (S : σ → Watch Ω κ) (R T : Finset σ) (x : ℝ) (j : κ) :=
  anyAt R (fun s => (S s).crowdedAt x) j ∪ spoiled S T j

structure Family (S : σ → Watch Ω κ) (R T : Finset σ) (J : Finset κ)
    (μ : Measure Ω) (x k w : ℝ) : Prop where
  gap : Middle x w
  big : Huge (w/4)
  parents : 1 ≤ k
  small : ∀ s ∈ R, Small (S s) μ J x k w
  short : ∀ s ∈ T, Short (S s) μ J x k
  small_card : (R.card:ℝ) ≤ exp (w/4)
  short_card : (T.card:ℝ) ≤ exp (w/4)
  trials : Bulk x k J.card 3

theorem Family.spoiled_bound (h : Family S R T J μ x k w) {G : Finset κ} (hg : G ⊆ J)
    (hA : 1 ≤ A) (hj : (G.card:ℝ) ≤ k*exp (A*x+w)) :
    Limited μ G x k (k*exp (A*x-w/2)) (spoiled S R) := by
  have hc s (hs : s ∈ R) := (h.small s hs).restrict hg
  have hd : ∀ s ∈ R, Limited μ G x k (k*exp (A*x-w)) ((S s).poor) := fun s hs =>
    ⟨fun _ hj => ((hc s hs).measurable hj).1,fun _ _ hv =>
      (hc s hs).poor_mean h.gap h.parents hv hA hj⟩
  refine (limit_any hd).mono ?_
  have hk := zero_le_one.trans h.parents
  apply (mul_le_mul_of_nonneg_right h.small_card (by positivity : 0 ≤ k*exp (A*x-w))).trans
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [h.gap.pos])) hk



theorem Family.exceptional_bound [IsProbabilityMeasure μ] (h : Family S R T J μ x k w) :
    Limited μ J x k (k*exp (x-w/2)) (exceptional S R T x) := by
  have hx := h.gap.huge
  have hk := zero_le_one.trans h.parents
  have hr : ∀ s ∈ R, Limited μ J x k (k*powR x (8104/10000)) ((S s).crowdedAt x) :=
    fun s hs => ⟨fun _ hj => ((h.small s hs).measurable hj).2,fun _ _ hv =>
      (h.small s hs).excess_mean h.gap h.big h.parents hv h.trials⟩
  have ht : ∀ s ∈ T, Limited μ J x k (k*powR x (9803/10000)) ((S s).poor) :=
    fun s hs => ⟨fun j hj => nearby_meas (h.short s hs).meas ((h.short s hs).inside j hj),
      fun _ _ hv => (h.short s hs).near hx h.parents hv⟩
  apply ((limit_any hr).pair (limit_any ht)).mono
  have hc : exp (w/4) ≤ powR x (1/10000) :=
    exp_le_exp.mpr (by linarith [h.gap.small,h.gap.pos])
  have hl : Bulk x k (k*powR x (8104/10000)) (8104/10000) := le_rfl
  have hm : Bulk x k (k*powR x (9803/10000)) (9803/10000) := le_rfl
  have h₁ := hl.left (show Cap x (R.card:ℝ) (1/10000) from
    ⟨Nat.cast_nonneg _,h.small_card.trans hc⟩) hk
  have h₂ := hm.left (show Cap x (T.card:ℝ) (1/10000) from
    ⟨Nat.cast_nonneg _,h.short_card.trans hc⟩) hk
  apply le_trans (h₁.add h₂ hx hk (c:=99/100) (by norm_num) (by norm_num))
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [h.gap.small,h.gap.pos])) hk



variable {j : κ} {r : Ω} {s : σ}

omit [MeasurableSpace Ω] in
theorem no_hit (h : r ∉ spoiled S R j) (hs : s ∈ R) {i : (S s).Tag}
    (hi : i ∈ (S s).atPoint j) : r ∉ (S s).hit i :=
  fun hr => h (Set.mem_iUnion₂.mpr ⟨s,hs,Set.mem_iUnion₂.mpr ⟨i,hi,hr⟩⟩)

omit [MeasurableSpace Ω] in
theorem no_short_hit (h : r ∉ exceptional S R T x j) (hs : s ∈ T) {i : (S s).Tag}
    (hi : i ∈ (S s).atPoint j) : r ∉ (S s).hit i :=
  no_hit (fun hr => h (.inr hr)) hs hi

omit [MeasurableSpace Ω] in
theorem no_excess (h : r ∉ exceptional S R T x j) (hs : s ∈ R) :
    powR (S s).y (8/10)*Counts.count ((S s).atPoint j) (S s).hit r ≤
      40*x*(S s).factor :=
  le_of_not_gt fun hr => h (.inl (Set.mem_iUnion₂.mpr ⟨s,hs,hr⟩))


end Watch
end Hubbard.Cascade

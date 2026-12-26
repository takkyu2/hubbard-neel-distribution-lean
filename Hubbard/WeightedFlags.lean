module

public import Hubbard.MeanTriggers

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
variable {X ι κ : Type} [Fintype ι] {q : ι → ℝ} {i j : ℕ}
variable {ν : Measure (Space X)} {l : ι → Space X → ℝ} {Y : ι → Finset X}
    {M : ι → Finset κ} {v : ι → ℝ}
open IMS.Frame
variable {score : ι → Space X → ℝ} {r : Space X} {T : Finset ι}
variable [Fintype X] [IsProbabilityMeasure ν] {E : ι → Set (Space X)}
variable [DecidableEq ι]

structure WeightedFlags (ν : Measure (Space X)) (T : Finset ι) (v : ι → ℝ) (l : ι → Space X → ℝ)
    (x k : ℝ) : Prop where
  size : ∀ j ∈ T, 1 ≤ v j
  middle : Bulk x k (∑ j ∈ T, v j * chance ν l j) (811/1000)
  coarse : Bulk x k (∑ j ∈ univ \ T, chance ν l j) (-8/1000)

omit [Fintype X] [IsProbabilityMeasure ν] in
theorem WeightedFlags.total (h : WeightedFlags ν T v l x k) (hx : Huge x) (hk : 0 ≤ k) :
    Flashes ν l x k := by
  have hm : Bulk x k (∑ j ∈ T, chance ν l j) (811/1000) := by
    refine le_trans (sum_le_sum fun j hj => ?_) h.middle
    exact le_mul_of_one_le_left (chance_nn _ _ _) (h.size j hj)
  unfold Flashes
  rw [← sum_sdiff (subset_univ T)]
  exact (h.coarse.add hm hx hk (by norm_num : (-8/1000:ℝ) ≤ 811/1000) le_rfl).relax hx.nn hk
    (by norm_num)

omit [Fintype X] [IsProbabilityMeasure ν] in
theorem WeightedFlags.sum (h : WeightedFlags ν T v l x k) (hk : 0 ≤ k)
    {f : ι → ℝ} (hm : ∀ j ∈ T, f j ≤ powR x a * v j) :
    Bulk x k (∑ j ∈ T, f j * chance ν l j) (811/1000+a) := by
  apply le_trans _ (show powR x a * (∑ j ∈ T, v j * chance ν l j) ≤ _ from
    h.middle.left (generated x a) hk)
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm j hj) (chance_nn _ _ _)

theorem weightedFlags (hx : Huge x) (hk : 0 ≤ k) (cs : ∀ j, Continuous (score j))
    (hv : ∀ j ∈ T, 1 ≤ v j)
    (hn : ∀ j ∈ univ \ T, ∀ r, 0 ≤ score j r)
    (hc : Bulk x k (univ \ T).card 3) (ht : Bulk x k (∑ j ∈ T, v j) 4)
    (he : ∀ j ∈ T, MeasurableSet (E j))
    (hs : ∀ j ∈ T, ∀ r, r ∉ E j → score j r = 0)
    (hp : Bulk x k (∫ r, ∑ j ∈ univ \ T, score j r ∂ν) (-9/1000))
    (hm : Bulk x k (∑ j ∈ T, v j * ν.real (E j)) (8105/10000)) :
    WeightedFlags ν T v (logits x score) x k := by
  refine ⟨hv,?_,?_⟩
  · apply le_trans (chance_weighted x cs he hs (v:=v) (ν:=ν)
      (fun j hj => zero_le_one.trans (hv j hj)))
    exact (hm.add (ht.mul (generated x (-50)) hk) hx hk le_rfl (by norm_num)).relax
      hx.nn hk (by norm_num)
  apply le_trans (chance_coarse (ν:=ν) hx.nn cs hn)
  have h₁ := hp.left (hx.num (y:=4) (by norm_num) (by norm_num)) hk
  exact (h₁.add (hc.mul (generated x (-25)) hk) hx hk le_rfl (by norm_num)).relax hx.nn hk
    (by norm_num)

end Hubbard.Cascade

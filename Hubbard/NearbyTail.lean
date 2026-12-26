module

public import Hubbard.ScaleTails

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


def nearby (U : κ → Finset ι) (E : ι → Set Ω) (j : κ) := ⋃ i ∈ U j, E i

theorem nearby_meas (he : ∀ i ∈ I, MeasurableSet (E i)) {j : κ}
    (hu : U j ⊆ I) : MeasurableSet (nearby U E j) :=
  Finset.measurableSet_biUnion _ fun i hi => he i (hu hi)

theorem exposure {f : ι → ℝ} (hf : ∀ i ∈ I, 0 ≤ f i) (hu : ∀ j ∈ J, U j ⊆ I)
    (hw : ∀ i ∈ I, ((J.filter (fun j => i ∈ U j)).card:ℝ) ≤ W) :
    ∑ j ∈ J, ∑ i ∈ U j, f i ≤ W * ∑ i ∈ I, f i := by
  have hs j (hj : j ∈ J) : ∑ i ∈ U j, f i = ∑ i ∈ I, if i ∈ U j then f i else 0 := by
    rw [← sum_filter,show I.filter (fun i => i ∈ U j) = U j from by
      ext i;exact mem_filter.trans ⟨And.right,fun h => ⟨hu j hj h,h⟩⟩]
  rw [sum_congr rfl hs,sum_comm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hw i hi) (hf i hi)

theorem nearby_le (ν : Measure Ω) [IsProbabilityMeasure ν]
    (E : ι → Set Ω) (hu : ∀ j ∈ J, U j ⊆ I)
    (hw : ∀ i ∈ I, ((J.filter (fun j => i ∈ U j)).card:ℝ) ≤ W) :
    ∑ j ∈ J, ν.real (nearby U E j) ≤ W * ∑ i ∈ I, ν.real (E i) :=
  le_trans (sum_le_sum fun j _ => measureReal_biUnion_finset_le (U j) E)
    (exposure (fun _ _ => measureReal_nonneg) hu hw)



theorem ScaleTail.near (ht : ScaleTail μ I E x k y) (hx : Huge x) (hk : 1 ≤ k)
    (hd : Bias.Dominated μ ν (tiltCap x k)) (hy : 0 ≤ y)
    (hu : ∀ j ∈ J, U j ⊆ I) (hw : ∀ i ∈ I,
      ((J.filter (fun j => i ∈ U j)).card:ℝ) ≤ powR x b) :
    Bulk x k (∑ j ∈ J, ν.real (nearby U E j)) (8103/10000+b) := by
  have he : Bulk x k (∑ i ∈ I, ν.real (E i)) (8103/10000) :=
    le_trans (le_mul_of_one_le_left (sum_nonneg (fun _ _ => measureReal_nonneg))
      (one_le_exp (by positivity : 0 ≤ 81/100*y))) (ht.mean hx hk hd)
  exact le_trans (nearby_le ν E hu hw) (he.left (generated x b) (zero_le_one.trans hk))


end Hubbard.Cascade

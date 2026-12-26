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
variable {w : ℝ}

variable {σ : Type} {R T : Finset σ} {B D : κ → Set Ω} {H : σ → κ → Set Ω}



structure Limited (μ : Measure Ω) (J : Finset κ) (x k b : ℝ) (B : κ → Set Ω) : Prop where
  meas : ∀ j ∈ J, MeasurableSet (B j)
  bound : ∀ ν : Measure Ω, IsProbabilityMeasure ν → Bias.Dominated μ ν (tiltCap x k) →
    ∑ j ∈ J, ν.real (B j) ≤ b

theorem Limited.mono (h : Limited μ J x k b B) (hc : b ≤ c) : Limited μ J x k c B :=
  ⟨h.meas,fun _ hv hd => (h.bound _ hv hd).trans hc⟩

theorem Limited.reduce (h : Limited μ J x k b B) {A : Finset κ} (ha : A ⊆ J) :
    Limited μ A x k b B := by
  refine ⟨fun j hj => h.meas j (ha hj),fun ν hv hd => ?_⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => measureReal_nonneg)
    (h.bound ν hv hd)

theorem Limited.pair (h : Limited μ J x k b B) (g : Limited μ J x k c D) :
    Limited μ J x k (b+c) (fun j => B j ∪ D j) := by
  refine ⟨fun j hj => (h.meas j hj).union (g.meas j hj),fun ν hv hd => ?_⟩
  apply le_trans _ (add_le_add (h.bound ν hv hd) (g.bound ν hv hd))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => measureReal_union_le _ _

def anyAt (T : Finset σ) (H : σ → κ → Set Ω) (j : κ) := ⋃ t ∈ T, H t j

theorem limit_any (h : ∀ t ∈ T, Limited μ J x k b (H t)) :
    Limited μ J x k ((T.card:ℝ)*b) (anyAt T H) := by
  refine ⟨fun j hj => Finset.measurableSet_biUnion _ fun t ht => (h t ht).meas j hj,
    fun ν hv hd => ?_⟩
  apply le_trans (sum_le_sum fun j _ => measureReal_biUnion_finset_le T (fun t => H t j))
  rw [sum_comm]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul T _ b fun t ht => (h t ht).bound ν hv hd



theorem Limited.count (h : Limited μ J x k b B)
    (hd : Bias.Dominated μ ν (tiltCap x k)) :
    Integrable (Counts.count J B) ν ∧ ∫ r, Counts.count J B r ∂ν ≤ b :=
  ⟨integrable_count ν h.meas, (count_integral ν h.meas).le.trans (h.bound ν inferInstance hd)⟩


end Hubbard.Cascade

module

public import Hubbard.Answer

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard.Problem

/-- Uniformity includes all choices of the two ground vectors. It also allows
extra data, for example the spectral resolution attached to a measurement. -/
theorem joint_guard {α : Type} (s : α → Instance) (P : α → Prop)
    (h : ∀ f : ℕ → α, Simultaneous (s ∘ f) → ∀ᶠ n in atTop, P (f n)) :
    ∃ N : ℕ, ∀ i, N ≤ (s i).side → (s i).ratio ≤ 1/(N+1:ℝ) → P i := by
  by_contra! hn
  choose f hf hg hh using hn
  have hs : Simultaneous (s ∘ f) := by
    refine ⟨tendsto_atTop_mono (f:=id) hf tendsto_id,?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (div_pos (s (f n)).ht (s (f n)).hu).le) hg
  obtain ⟨n,hp⟩ := (h f hs).exists
  exact hh n hp

theorem uniform_scalars {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ i : Instance, N ≤ i.side → i.ratio ≤ 1/(N+1:ℝ) →
      |i.qV - R^2| < ε ∧ |i.pV - 2*R^2/3| < ε := by
  apply joint_guard id
  intro f h
  change Simultaneous f at h
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp h.neel.1 ε he).and
    (Metric.tendsto_nhds.mp h.pair.1 ε he)

variable {ι : Type} {l : Filter ι} {s : ι → Instance}

structure Regime (l : Filter ι) (s : ι → Instance) : Prop where
  side : Tendsto (fun i => (s i).side) l atTop
  ratio : Tendsto (fun i => (s i).ratio) l (𝓝 0)

theorem Regime.limit (h : Regime l s) {Y : Type} [TopologicalSpace Y] {F : ι → Y} {y : Y}
    (hF : ∀ f : ℕ → ι, Simultaneous (s ∘ f) → Tendsto (F ∘ f) atTop (𝓝 y)) :
    Tendsto F l (𝓝 y) := by
  intro U hU
  obtain ⟨N,hN⟩ := joint_guard s (fun i => F i ∈ U)
    (fun f hf => (hF f hf).eventually hU)
  change ∀ᶠ i in l, F i ∈ U
  filter_upwards [h.side.eventually (eventually_ge_atTop N),
    h.ratio.eventually_le_const (by positivity : (0:ℝ) < 1/(N+1:ℝ))] with i hi hj
  exact hN i hi hj

theorem Regime.scalars (h : Regime l s) :
    Tendsto (fun i => (s i).qV) l (𝓝 (R^2)) ∧
      Tendsto (fun i => (s i).pV) l (𝓝 (2*R^2/3)) :=
  ⟨h.limit (fun _ hs => hs.neel.1),h.limit (fun _ hs => hs.pair.1)⟩

theorem Regime.spin (h : Regime l s) (a : Vector3) (ha : UnitAxis a)
    (μ : ι → ProbabilityMeasure ℝ) (hm : ∀ i, Spectral (s i).v ((s i).spin a) (μ i)) :
    Tendsto μ l (𝓝 (Weak.uniform R radius_pos)) :=
  h.limit (fun f hs => hs.spin_law a ha _ (fun n => hm (f n)))

theorem Regime.pseudospin (h : Regime l s) (a : Vector3) (ha : UnitAxis a)
    (μ : ι → ProbabilityMeasure ℝ) (hm : ∀ i, Spectral (s i).w ((s i).pairDensity a) (μ i)) :
    Tendsto μ l (𝓝 (Weak.uniform R radius_pos)) :=
  h.limit (fun f hs => hs.pseudospin_law a ha _ (fun n => hm (f n)))

theorem Regime.charge (h : Regime l s)
    (ν : ι → ProbabilityMeasure ℝ) (hm : ∀ i, Spectral (s i).w (s i).staggeredCharge (ν i)) :
    Tendsto ν l (𝓝 (Weak.uniform (2*R) (mul_pos (by norm_num) radius_pos))) :=
  h.limit (fun f hs => hs.charge_law _ (fun n => hm (f n)))

end Hubbard.Problem

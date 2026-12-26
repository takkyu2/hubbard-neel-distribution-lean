module

public import Hubbard.StageSizes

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
variable {μ : Measure (Space X)} {w : ι → ℝ}
variable {p : ι → ℝ}
variable {U : Finset κ} {F : κ → Space X → ℝ} {f g : Space X → ℝ}
  {I : Config ι → Finset κ}
variable [DecidableEq κ] {S : Finset X} {B H : ℝ}

/-- Uniform residual error after assigning an explicit price to each flag. -/
structure Recovery (μ : Measure (Space X)) (x k d : ℝ) (T : Finset ι) (w : ι → ℝ)
    (score : ι → Space X → ℝ) (U : Finset κ) (M : ι → Finset κ)
    (F : κ → Space X → ℝ) (f : Space X → ℝ) (p : ι → ℝ) (g : Space X → ℝ) : Prop where
  price : Tariff p w T x
  fixed : ∀ r σ, |exp x * f r - ∑ z ∈ survive U M univ σ, F z r| ≤
    g r + ∑ j, loss x p score j σ r
  avg : ∀ ν : Measure (Space X), IsProbabilityMeasure ν → Bias.Dominated μ ν (tiltCap x k) →
    Integrable g ν ∧ (∫ r, g r ∂ν) ≤ exp x * d / 4

theorem Recovery.limit (h : Recovery μ x k d T w score U M F f p g)
    (hs : Decisions μ x k T w score E)
    (hz : Sizes k x K C W b B H U M q S Y v)
    (hd : k * powR x (-1/10000) ≤ d) (hf : Continuous f)
    (ht : Stages ν (logits x score) F x K C W (Readout.charge ν S b B H Y v (logits x score)))
    (hv : Bias.Dominated μ ν (tiltCap x k))
    (hc : Bulk x k (∫ r, coarse T score r ∂ν) (-9/1000)) :
    (∫ r, f r ∂ν) < d/2 := by
  have ha := hs.average hv hc
  obtain ⟨hi,hm⟩ := h.avg ν inferInstance hv
  have hl := hs.compare ha h.price hf ht.cd hi h.fixed
  exact hs.huge.target hs.parents hd hl ((hz.seven hs ha).retained ht) hm

theorem Recovery.tail [IsProbabilityMeasure μ] {A : Set (Space X)}
    (h : Recovery μ x k d T w score U M F f p g)
    (hs : Decisions μ x k T w score E)
    (hz : Sizes k x K C W b B H U M q S Y v)
    (hd : k * powR x (-1/10000) ≤ d) (hf : Continuous f)
    (hb : ∀ r, f r ≤ k * powR x (1/10000))
    (ht : let ν := Bias.law μ (tilt x f (coarse T score))
          Stages ν (logits x score) F x K C W (Readout.charge ν S b B H Y v (logits x score)))
    (hm : MeasurableSet A) (ha : ∀ r ∈ A, coarse T score r = 0) (hu : ∀ r ∈ A, d ≤ f r) :
    μ.real A ≤ exp (-(k * powR x (8001/10000))) := by
  apply tilted_exclusion hs.huge (zero_le_one.trans hs.parents) hd hf hs.penalty.1 hb
    hs.penalty.2 hm ha hu
  intro ν hv hc
  let : IsProbabilityMeasure ν := Bias.prob _ (tilt_cont x hf hs.penalty.1)
  exact h.limit hs hz hd hf ht hv hc

end Hubbard.Cascade

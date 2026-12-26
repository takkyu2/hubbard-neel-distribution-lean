module

public import Hubbard.NeighborhoodPacking
public import Hubbard.PoorMean
public import Hubbard.ExcessMean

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



/-- A prescribed finite family of tests and the list relevant to each point. -/
structure Watch (Ω κ : Type) where
  Tag : Type
  pool : Finset Tag
  hit : Tag → Set Ω
  atPoint : κ → Finset Tag
  y : ℝ
  factor : ℕ

namespace Watch

variable {F : Watch Ω κ}

def poor (F : Watch Ω κ) := nearby F.atPoint F.hit
def crowdedAt (F : Watch Ω κ) (x : ℝ) :=
  excess x (powR F.y (8/10)) F.factor F.atPoint F.hit

structure Input (F : Watch Ω κ) (μ : Measure Ω) (x k : ℝ) : Prop where
  nonneg : 0 ≤ F.y
  pool_size : Bulk x k F.pool.card 3
  meas : ∀ i ∈ F.pool, MeasurableSet (F.hit i)
  tail : ∃ P, Packable F.pool P F.factor ∧
    Tail μ F.pool F.hit P (quotaN x k F.y) (powR F.y (8/10))

structure Small (F : Watch Ω κ) (μ : Measure Ω) (J : Finset κ) (x k w : ℝ) : Prop
    extends Input F μ x k where
  few : (F.factor:ℝ) ≤ exp w
  power : 16*w ≤ powR F.y (8/10)
  top : F.y ≤ 94/100*x
  local_size : Incidences F.pool J F.atPoint (w/4)

theorem Small.restrict (h : Small F μ J x k w) {R : Finset κ} (hr : R ⊆ J) :
    Small F μ R x k w :=
  { h with local_size := h.local_size.restrict hr }

theorem Small.measurable (h : Small F μ J x k w) {j : κ} (hj : j ∈ J) :
    MeasurableSet (F.poor j) ∧ MeasurableSet (F.crowdedAt x j) :=
  ⟨nearby_meas h.meas (h.local_size.inside j hj),
    excess_meas _ _ _ h.meas (h.local_size.inside j hj)⟩



theorem Small.poor_mean (h : Small F μ J x k w) (hw : Middle x w) (hk : 1 ≤ k)
    (hd : Bias.Dominated μ ν (tiltCap x k)) (hA : 1 ≤ A) (hj : (J.card:ℝ) ≤ k*exp (A*x+w)) :
    ∑ j ∈ J, ν.real (F.poor j) ≤ k*exp (A*x-w) := by
  obtain ⟨P,hp,ht⟩ := h.tail
  have hb : exp (w/4) ≤ exp w := exp_le_exp.mpr (by linarith [hw.pos])
  exact Cascade.poor_mean hw hk hA hd h.nonneg h.power ht hp h.meas h.few hj
    h.local_size.inside (fun j hj => (h.local_size.direct j hj).trans hb)
    (fun i hi => (h.local_size.reverse i hi).trans hb)

theorem Small.excess_mean [IsProbabilityMeasure μ] (h : Small F μ J x k w) (hw : Middle x w)
    (hw' : Huge (w/4)) (hk : 1 ≤ k) (hd : Bias.Dominated μ ν (tiltCap x k))
    (hj : Bulk x k J.card 3) :
    Bulk x k (∑ j ∈ J, ν.real (F.crowdedAt x j)) (8104/10000) := by
  obtain ⟨P,hp,ht⟩ := h.tail
  have h₀ : exp w ≤ powR x (1/10000) := exp_le_exp.mpr (by linarith [hw.small])
  have h₁ : exp (w/4) ≤ exp w := exp_le_exp.mpr (by linarith [hw.pos])
  have h₂ : 1000000 ≤ w := hw.big
  refine Cascade.excess_mean hw.huge hk hd h.nonneg h.top
    (le_trans (by linarith : 2*(w/4+1) ≤ 16*w) h.power) ht hp h.pool_size h.meas hj
    h.local_size.inside h.local_size.direct
    (fun i hi => (h.local_size.reverse i hi).trans (h₁.trans h₀)) h.local_size.pack
    (h.few.trans h₀) ?_
  apply (bounded_pack hw').trans
  rw [show 4*(w/4) = w by ring]
  exact h₀



structure Short (F : Watch Ω κ) (μ : Measure Ω) (J : Finset κ) (x k : ℝ) : Prop
    extends Input F μ x k where
  few : (F.factor:ℝ) ≤ powR x (1/10000)
  power : 2*(3*x+1) ≤ powR F.y (8/10)
  top : F.y ≤ 94/100*x
  inside : ∀ j ∈ J, F.atPoint j ⊆ F.pool
  multi : ∀ i ∈ F.pool, ((J.filter (fun j => i ∈ F.atPoint j)).card:ℝ) ≤ powR x (17/100)

theorem Short.near (h : Short F μ J x k) (hx : Huge x) (hk : 1 ≤ k)
    (hd : Bias.Dominated μ ν (tiltCap x k)) :
    Bulk x k (∑ j ∈ J, ν.real (F.poor j)) (9803/10000) := by
  obtain ⟨P,hp,ht⟩ := h.tail
  have hs : ScaleTail μ F.pool F.hit x k F.y :=
    ⟨h.top,h.power,h.pool_size,h.meas,P,F.factor,hp,h.few,ht⟩
  exact (hs.near hx hk hd h.nonneg h.inside h.multi).relax hx.nn (zero_le_one.trans hk)
    (by norm_num)


end Watch
end Hubbard.Cascade

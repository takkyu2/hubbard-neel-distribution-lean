module

public import Hubbard.PrefixBounds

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
variable [Fintype X] [DecidableEq ι] [DecidableEq κ] [IsProbabilityMeasure ν]
    {U : Finset κ} {S : Finset X} {F : κ → Space X → ℝ} {B H : ℝ}

structure Seven (ν : Measure (Space X)) (k x K C W b B H : ℝ)
    (U : Finset κ) (M : ι → Finset κ) (q : ι → ℝ)
    (S : Finset X) (Y : ι → Finset X) (v : ι → ℝ) (l : ι → Space X → ℝ) : Prop where
  large : Huge x
  nn : 0 ≤ k
  signed : Cap x K (1/10000)
  symbol : Cap x C (1/10000)
  overlap : Cap x W (1/10000)
  slope : Cap x b (-106/100)
  space : Cap x B (1/10000)
  delta : Cap x H (1/10000)
  labels : Bulk x k U.card (2001/1000)
  sites : Bulk x k S.card (2001/1000)
  width : ∀ z, powR x (16/100) ≤ q z
  fee : ∀ z, (Y z).card * v z^2 * q z ≤ powR x (1/1000)
  area : ∀ z, q z < powR x (floorExp 0) → (M z).card ≤ powR x (1/1000) * q z
  hits : Flashes ν l x k

omit [Fintype X] [DecidableEq ι] [DecidableEq κ] [IsProbabilityMeasure ν] in
theorem Seven.cost (h : Seven ν k x K C W b B H U M q S Y v l)
    (hi : i ≤ 6) (hN : Bulk x k N (98/100+trialExp i)) :
    stageCost K C (stepH x i) W N (Readout.charge ν S b B H Y v l (prefixSet x q i)) ≤
      k * powR x (99/100) := by
  obtain ⟨hl,hu⟩ := trialExp_range hi
  exact h.large.stage h.nn (le_trans (by norm_num) hl) h.signed h.symbol h.overlap hN
    (h.large.charge h.nn hu h.space h.delta h.sites h.slope
      (h.hits.rate h.large h.nn h.fee i))

theorem Seven.retained (h : Seven ν k x K C W b B H U M q S Y v l)
    (g : Stages ν l F x K C W (Readout.charge ν S b B H Y v l)) :
    |kept ν l F U M univ| ≤ 7 * (k * powR x (99/100)) := by
  have h₀ := h.cost (i:=0) (by norm_num) (h.labels.relax h.large.nn h.nn
    (by norm_num [trialExp]))
  have ht := g.total U M (prefixSet x q) (stepH x) 6 _ h.large.trial h₀
    (fun i hi => ⟨prefix_step h.large q i,
      h.cost (i:=i+1) hi (h.hits.volume h.large h.nn h.area i)⟩)
  rw [prefix_full h.width] at ht
  norm_num at ht
  exact ht

end Hubbard.Cascade

module

public import Hubbard.MaskedMean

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

theorem Huge.loss_small (hx : Huge x) (hk : 1 ≤ k)
    (hd : k*powR x (-1/10000) ≤ d) :
    8*(k*powR x (995/1000)) < exp x * d / 4 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<4)]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hd (exp_pos x).le)
  rw [mul_left_comm (exp x),show exp x = powR x 1 by simp [powR],← powR_add]
  rw [show 8*(k*powR x (995/1000))*4 = k*(powR x (995/1000)*32) by ring]
  apply mul_lt_mul_of_pos_left _ (zero_lt_one.trans_le hk)
  refine lt_of_lt_of_le ?_ (powR_mono hx.nn (a:=995/1000 + 1/10000) (by norm_num))
  rw [powR_add]
  exact mul_lt_mul_of_pos_left ((by norm_num : (32:ℝ) < 10^20).trans_le hx.slack) (pos _ _)

theorem Huge.target (hx : Huge x) (hk : 1 ≤ k) (hd : k*powR x (-1/10000) ≤ d)
    (hc : exp x * y - z ≤ u + k * powR x (995/1000))
    (hz : |z| ≤ 7 * (k * powR x (99/100))) (hu : u ≤ exp x * d / 4) :
    y < d/2 := by
  have h := mul_le_mul_of_nonneg_left
    (powR_mono hx.nn (by norm_num : (99/100:ℝ) ≤ 995/1000)) (zero_le_one.trans hk)
  apply lt_of_mul_lt_mul_left _ (exp_pos x).le
  linarith only [hx.loss_small hk hd,h,hc,hu,(le_abs_self _).trans hz]

structure Sizes (k x K C W b B H : ℝ) (U : Finset κ) (M : ι → Finset κ) (q : ι → ℝ)
    (S : Finset X) (Y : ι → Finset X) (v : ι → ℝ) : Prop where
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

omit [DecidableEq κ] [Fintype X] [IsProbabilityMeasure ν] in
theorem Sizes.seven (h : Sizes k x K C W b B H U M q S Y v)
    (hr : Decisions μ x k T w score E)
    (hv : WeightedFlags ν T (weights w) l x k) : Seven ν k x K C W b B H U M q S Y v l := by
  have hk := zero_le_one.trans hr.parents
  exact ⟨hr.huge,hk,h.signed,h.symbol,h.overlap,h.slope,h.space,h.delta,h.labels,h.sites,h.width,
    h.fee,h.area,hv.total hr.huge hk⟩

end Hubbard.Cascade

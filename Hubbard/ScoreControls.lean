module

public import Hubbard.ScoreCost
public import Hubbard.ScaleDecisions

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
variable {X ι : Type} {I : Finset ι} {G : Electron.Lattice X} {Y : ι → Finset X}
   {S S' : Finset X} {f g : Space X → ℝ} {s : ι → Space X → ℝ}
open IMS.Frame
variable [Fintype ι] {q : ι → ℝ} {score : ι → Space X → ℝ}

theorem Scores.coarse_bound [DecidableEq ι] (h : Scores G x Y q score)
    (hS : ∀ j ∈ univ \ I, Y j ⊆ S)
    (hw : ∀ j ∈ univ \ I, powR x (188/100) ≤ q j) :
    Slope G S (coarse I score) (powR x (-1879/1000)) := by
  have hu (j) (hj : j ∈ univ \ I) : Slope G (Y j) (score j)
      (powR x (1/20000 + -(188/100))) := by
    have hb := (generated x (1/20000)).mul (inv_cap x (hw j hj))
    exact expand (h.osc j) Subset.rfl hb.1 hb.2
  have hd := (h.degree.subset (subset_univ _)).slope hS hu (pos _ _).le
  have hv := (small_ok x).mul (generated x (1/20000 + -(188/100)))
  exact expand hd Subset.rfl hv.1 (hv.relax h.huge.nn (by norm_num)).2

theorem tilt_slope (hx : Huge x) (hf : Slope G S f (powR x (-199/100)))
    (hg : Slope G S g (powR x (-1879/1000))) :
    Slope G S (tilt x f g) (basic x) := by
  have h₁ := (generated x (8003/10000)).mul (generated x (-199/100))
  have h₂ := (generated x (81/100)).mul (generated x (-1879/1000))
  have hh := h₁.add h₂ hx (c:=-1069/1000) (by norm_num) (by norm_num)
  exact expand (slope_diff (slope_mul hf (pos _ _).le) (slope_mul hg (pos _ _).le))
    Subset.rfl hh.1 (hh.relax hx.nn (by norm_num)).2

theorem Scores.controls [DecidableEq ι] {κ : Type} [Fintype κ]
    {Z : κ → Finset X} {D : κ → Space X → ℝ} {μ : Measure (Space X)}
    {w : ι → ℝ} {E : ι → Set (Space X)}
    (h : Scores G x Y q score) (hd : Decisions μ x k I w score E)
    (hS : ∀ j ∈ univ \ I, Y j ⊆ S)
    (hw : ∀ j ∈ univ \ I, powR x (188/100) ≤ q j)
    (hf : Slope G S f (powR x (-199/100))) (hcf : Continuous f)
    (hZ : Overlap Z W) (hW : Cap x W (1/10000)) (hD : Supported Z D C) :
    Controls G Z D S Y (inverse q) (tilt x f (coarse I score)) (logits x score)
      W (basic x) 1 (small x) C :=
  ⟨hZ,tilt_slope h.huge hf (h.coarse_bound hS hw),h.huge.basic_range.1,
    h.huge.basic_range.2,hW.combine h.huge,h.cost,h.price hW,tilt_cont _ hcf hd.penalty.1,
    logits_cont hd.smooth _,hD⟩

end Hubbard.Cascade

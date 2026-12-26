module

public import Hubbard.DeletionLoss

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

omit [DecidableEq ι] in
theorem extra_int (cs : ∀ j, Continuous (score j)) (x : ℝ) (p : ι → ℝ) :
    Integrable (extra x p score) ν :=
  (int_odds (logits_cont cs x) p univ).add (integrable_const _)

theorem Decisions.extra_mean (h : Decisions μ x k T w score E)
    (hv : WeightedFlags ν T (weights w) (logits x score) x k)
    (hp : Tariff p w T x) :
    Bulk x k (∫ r, extra x p score r ∂ν) (995/1000) := by
  have hk := zero_le_one.trans h.parents
  unfold extra
  rw [integral_add (int_odds (logits_cont h.smooth x) p univ) (integrable_const _),
    odds_mean (logits_cont h.smooth x) p univ,integral_const,probReal_univ,one_smul]
  exact ((hp.bill hv h.huge hk h.upper).add (h.total.mul (generated x (-22)) hk)
    h.huge hk le_rfl (by norm_num)).relax h.huge.nn hk (by norm_num)

omit [Fintype X] [DecidableEq ι] in
theorem decisions_add (l : ι → Space X → ℝ) (f g : Config ι → Space X → ℝ) (r : Space X) :
    decisions l (fun σ y => f σ y + g σ y) r = decisions l f r + decisions l g r := by
  simp only [Readout.decisions,mul_add,sum_add_distrib]

omit [Fintype X] [DecidableEq ι] in
theorem compare_fixed (hx : Huge x)
    (hr : ∀ σ, |exp x * f r - ∑ z ∈ I σ, F z r| ≤ g r + ∑ j, loss x p score j σ r) :
    |exp x * f r - tests (logits x score) I F r| ≤ g r + extra x p score r := by
  let l := logits x score
  let D := fun σ y => ∑ z ∈ I σ, F z y
  have h₁ := decisions_abs l (fun σ y => exp x * f y - D σ y) r
  have h₂ := decisions_mono (F:=fun σ y => |exp x * f y - D σ y|)
    (P:=fun σ y => g y + ∑ j, loss x p score j σ y) l r hr
  rw [decisions_sub,decisions_fixed] at h₁
  rw [decisions_add,decisions_fixed] at h₂
  exact h₁.trans (h₂.trans (add_le_add le_rfl (loss_sum hx.nn p score r)))

theorem Decisions.compare (h : Decisions μ x k T w score E)
    (hv : WeightedFlags ν T (weights w) (logits x score) x k)
    (hp : Tariff p w T x) (hf : Continuous f) (hF : ∀ z, Continuous (F z))
    (hg : Integrable g ν)
    (hr : ∀ r σ, |exp x * f r - ∑ z ∈ I σ, F z r| ≤ g r + ∑ j, loss x p score j σ r) :
    exp x * (∫ r, f r ∂ν) - (∫ r, tests (logits x score) I F r ∂ν) ≤
      (∫ r, g r ∂ν) + k * powR x (995/1000) := by
  have ht := int_tests (ν:=ν) (logits_cont h.smooth x) hF I
  have hi := (continuous_int (ν:=ν) hf).const_mul (exp x)
  have he := extra_int (ν:=ν) h.smooth x p
  have hu := integral_mono (hi.sub ht) (hg.add he) (fun r =>
    (le_abs_self _).trans (compare_fixed (r:=r) (I:=I) (F:=F) (f:=f) (g:=g) h.huge (hr r)))
  simp only [Pi.sub_apply,Pi.add_apply] at hu
  rw [integral_sub hi ht,integral_add hg he,integral_const_mul] at hu
  exact hu.trans (add_le_add le_rfl (h.extra_mean hv hp))

end Hubbard.Cascade

module

public import Hubbard.SevenStages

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

def logit (x y : ℝ) := 100*x*(y-1/2)

theorem prob_exp (z : ℝ) : probability z ≤ exp z := by
  rw [probability_eq,div_le_iff₀ (by positivity),mul_add,mul_one,← exp_add,add_neg_cancel,
    exp_zero]
  linarith [exp_pos z]

theorem prob_reverse (z : ℝ) : 1-probability z ≤ exp (-z) := by
  rw [probability_eq,sub_div' (by positivity : 1+exp (-z) ≠ 0),div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (exp (-z))]

theorem logit_zero (x : ℝ) : probability (logit x 0) ≤ powR x (-50) :=
  (prob_exp _).trans_eq (congrArg exp (by unfold logit;ring))

theorem miss (hx : 0 ≤ x) (ha : 3/4 ≤ a) :
    1-probability (logit x a) ≤ powR x (-25) := by
  apply (prob_reverse _).trans
  rw [powR,exp_le_exp,logit]
  nlinarith

theorem logit_upper (hx : 0 ≤ x) (ha : 0 ≤ a) :
    probability (logit x a) ≤ 4*a+powR x (-25) := by
  rcases le_total a (1/4) with h|h
  · apply (prob_exp _).trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [powR,exp_le_exp,logit]
    nlinarith
  apply (prob_bounds _).2.trans
  linarith [pos x (-25)]

def logits (x : ℝ) (score : ι → Space X → ℝ) (j : ι) (r : Space X) :=
  logit x (score j r)

omit [Fintype ι] in
theorem logits_cont (cs : ∀ j, Continuous (score j)) (x : ℝ) (j : ι) :
    Continuous (logits x score j) := by
  unfold logits logit
  exact continuous_const.mul ((cs j).sub continuous_const)

omit [Fintype ι] in
theorem logits_diff (hx : 0 ≤ x) (score : ι → Space X → ℝ) (j : ι) (r s : Space X) :
    |logits x score j r - logits x score j s| = 100*x*|score j r - score j s| := by
  rw [logits,logits,logit,logit,← mul_sub,sub_sub_sub_cancel_right,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 100*x)]

theorem miss_conditional (hx : 0 ≤ x) (j : ι) (h : 3/4 ≤ score j r) :
    decisions (logits x score) (fun σ _ => if σ j then 0 else 1) r ≤ powR x (-25) := by
  have he : (fun (σ : Config ι) (_ : Space X) => if σ j then (0:ℝ) else 1) =
      (fun σ _ => 1 - if σ j then (1:ℝ) else 0) := by
    funext σ _
    split <;> norm_num
  rw [he,decisions_sub,decisions_fixed,decisions_marginal]
  exact miss hx h

end Hubbard.Cascade

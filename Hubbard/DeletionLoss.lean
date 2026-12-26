module

public import Hubbard.ScaleDecisions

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

/-- Cost of a deletion. Intermediate decisions may spend proportional to their side,
whereas a coarse decision may remove the entire parent. -/
def Tariff (p w : ι → ℝ) (T : Finset ι) (x : ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ i ∈ T, p i ≤ powR x (1/1000) * exp (w i)) ∧
    ∀ i ∈ univ \ T, p i ≤ powR x (1001/1000)

omit [Fintype X] [IsProbabilityMeasure ν] in
theorem Tariff.bill (hp : Tariff p w T x) (h : WeightedFlags ν T (weights w) l x k)
    (hx : Huge x) (hk : 0 ≤ k) (hw : ∀ i ∈ T, w i ≤ 94/100*x) :
    Bulk x k (∑ i, p i * chance ν l i) (994/1000) := by
  have hi : ∀ i ∈ T, p i ≤ powR x (18/100) * weights w i := by
    intro i hj
    apply (hp.2.1 i hj).trans
    rw [weights,powR,powR,powR,← exp_add,← exp_add,exp_le_exp]
    linarith only [hw i hj,hx.nn]
  have h₁ := h.sum hk hi
  have h₂ : Bulk x k (∑ i ∈ univ \ T, p i * chance ν l i) (-8/1000+1001/1000) := by
    have hc := h.coarse.left (generated x (1001/1000)) hk
    unfold Bulk at *
    rw [mul_sum] at hc
    exact le_trans (sum_le_sum fun i hj => mul_le_mul_of_nonneg_right
      (hp.2.2 i hj) (chance_nn ν l i)) hc
  rw [← sum_sdiff (subset_univ T)]
  exact (h₂.add h₁ hx hk le_rfl (by norm_num)).relax hx.nn hk (by norm_num)

def loss (x : ℝ) (p : ι → ℝ) (score : ι → Space X → ℝ) (i : ι)
    (σ : Config ι) (r : Space X) :=
  if σ i then p i else if 3/4 ≤ score i r then powR x 3 else 0

omit [Fintype X] [DecidableEq ι] in
theorem loss_mean (hx : 0 ≤ x) (p : ι → ℝ) (score : ι → Space X → ℝ) (i : ι) (r : Space X) :
    decisions (logits x score) (loss x p score i) r ≤
      p i * probability (logits x score i r) + powR x (-22) := by
  let l := logits x score
  let u := if 3/4 ≤ score i r then powR x 3 else 0
  have hh : u*(1-probability (l i r)) ≤ powR x (-22) := by
    by_cases h : 3/4 ≤ score i r
    · rw [show u = powR x 3 by simp [u,h]]
      refine (mul_le_mul_of_nonneg_left (miss hx h) (pos x 3).le).trans_eq ?_
      rw [← powR_add];norm_num
    rw [show u = 0 by simp [u,h],zero_mul]
    exact (pos _ _).le
  apply le_trans _ (add_le_add le_rfl hh)
  rw [← choice_marginal (logits x score) r i,
    ← choice_total (logits x score) r,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  cases h : σ i <;> simp [loss,h,u,mul_comm]

omit [Fintype ι] [Fintype X] [DecidableEq ι] in
theorem loss_nn (hp : ∀ i, 0 ≤ p i) (x : ℝ) (score : ι → Space X → ℝ)
    (i : ι) (σ : Config ι) (r : Space X) : 0 ≤ loss x p score i σ r := by
  unfold loss
  split
  · exact hp i
  split
  · exact (pos _ _).le
  exact le_rfl

def extra (x : ℝ) (p : ι → ℝ) (score : ι → Space X → ℝ) (r : Space X) :=
  (∑ i, p i * probability (logits x score i r)) + Fintype.card ι * powR x (-22)

omit [Fintype X] [DecidableEq ι] in
theorem loss_sum (hx : 0 ≤ x) (p : ι → ℝ) (score : ι → Space X → ℝ) (r : Space X) :
    decisions (logits x score) (fun σ y => ∑ i, loss x p score i σ y) r ≤ extra x p score r := by
  rw [decisions_sum _ (loss x p score)]
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,extra] using
    sum_le_sum (s:=univ) (fun i _ => loss_mean hx p score i r)

end Hubbard.Cascade

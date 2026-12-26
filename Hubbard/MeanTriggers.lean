module

public import Hubbard.LogitRates
public import Hubbard.CountMean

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

omit [Fintype ι] in
theorem chance_sum (cl : ∀ j, Continuous (l j)) (T : Finset ι) :
    ∑ j ∈ T, chance ν l j = ∫ r, ∑ j ∈ T, probability (l j r) ∂ν := by
  simpa using (odds_mean (ν:=ν) cl (fun _ => 1) T).symm

omit [Fintype ι] in
theorem int_chance (cl : ∀ j, Continuous (l j)) (T : Finset ι) :
    Integrable (fun r => ∑ j ∈ T, probability (l j r)) ν := by
  simpa using (int_odds (ν:=ν) cl (fun _ => 1) T)

omit [Fintype ι] in
theorem chance_coarse (hx : 0 ≤ x) (cs : ∀ j, Continuous (score j))
    (hn : ∀ j ∈ T, ∀ r, 0 ≤ score j r) :
    ∑ j ∈ T, chance ν (logits x score) j ≤
      4 * (∫ r, ∑ j ∈ T, score j r ∂ν) + T.card * powR x (-25) := by
  have hi : Integrable (fun r => ∑ j ∈ T, score j r) ν :=
    continuous_int (continuous_finsetSum _ fun j _ => cs j)
  rw [chance_sum (logits_cont cs _)]
  have hb (r : Space X) : ∑ j ∈ T, probability (logits x score j r) ≤
      4*(∑ j ∈ T, score j r) + T.card*powR x (-25) := by
    have h := sum_le_sum (s:=T) (fun j hj => logit_upper hx (hn j hj r))
    simpa only [logits,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] using h
  refine (integral_mono (int_chance (logits_cont cs _) _)
    ((hi.const_mul 4).add (integrable_const _)) hb).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul]
  simp

omit [Fintype ι] in
theorem chance_intermediate (x : ℝ) (cs : ∀ j, Continuous (score j))
    (hm : ∀ j ∈ T, MeasurableSet (E j)) (he : ∀ j ∈ T, ∀ r, r ∉ E j → score j r = 0) :
    ∑ j ∈ T, chance ν (logits x score) j ≤
      (∫ r, Counts.count T E r ∂ν) + T.card * powR x (-50) := by
  rw [chance_sum (logits_cont cs _)]
  have hb (r : Space X) : (∑ j ∈ T, probability (logits x score j r)) ≤
      Counts.count T E r + T.card * powR x (-50) := by
    rw [Counts.count_eq,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    by_cases hr : r ∈ E j
    · rw [Set.indicator_of_mem hr]
      exact (prob_bounds _).2.trans (le_add_of_nonneg_right (pos x _).le)
    rw [Set.indicator_of_notMem hr,zero_add,logits,he _ hj r hr]
    exact logit_zero x
  have hi := Counts.integrable_count ν hm
  refine (integral_mono (int_chance (logits_cont cs x) _) (hi.add (integrable_const _))
    hb).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (integrable_const _)]
  simp

omit [Fintype ι] in
theorem chance_single (x : ℝ) (cs : ∀ j, Continuous (score j))
    (i : ι) (A : Set (Space X)) (hm : MeasurableSet A)
    (h : ∀ r, r ∉ A → score i r = 0) :
    chance ν (logits x score) i ≤ ν.real A + powR x (-50) := by
  have hA : ∀ j ∈ ({i}:Finset ι), MeasurableSet ((fun _ : ι => A) j) := fun _ _ => hm
  have h' := chance_intermediate (ν:=ν) x cs hA (by simpa using h)
  rw [Counts.count_integral ν hA] at h'
  simpa using h'

omit [Fintype ι] in
theorem chance_weighted (x : ℝ) (cs : ∀ j, Continuous (score j))
    (hm : ∀ j ∈ T, MeasurableSet (E j)) (he : ∀ j ∈ T, ∀ r, r ∉ E j → score j r = 0)
    (hw : ∀ j ∈ T, 0 ≤ v j) :
    ∑ j ∈ T, v j * chance ν (logits x score) j ≤
      (∑ j ∈ T, v j * ν.real (E j)) + (∑ j ∈ T, v j) * powR x (-50) := by
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (chance_single x cs j _ (hm j hj) (he j hj)) (hw j hj)

end Hubbard.Cascade

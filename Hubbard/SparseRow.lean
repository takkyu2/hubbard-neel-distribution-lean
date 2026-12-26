module

public import Hubbard.AtomCost
public import Hubbard.Observation

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B]



open Circuit
variable {J : Type} {P : J → (S → B) →L[ℂ] (S → B)} {d : ℕ}
    {A D : S → B} {b c : ℝ}
variable {v : S → ℝ} {r K : ℝ} {f : S → B}

omit [Fintype S] in
theorem Rate.mono {L : (S → B) →L[ℂ] (S → B)} (h : Rate v L b) (hc : b ≤ c) :
    Rate v L c := by
  intro g a ha hh s
  exact (h ha hh s).trans (by gcongr)

omit [Fintype S] in
theorem Rate.sum (I : Finset J) (h : ∀ i ∈ I, Rate v (P i) r) :
    Rate v (∑ i ∈ I, P i) (I.card*r) := by
  intro g a ha hh s
  rw [sum_apply,Finset.sum_apply]
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun i hi => h i hi ha hh s).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul]; ring))

omit [Fintype S] in
theorem leaves.sum (I : Finset J) (h : ∀ i ∈ I, leaves (P i) A) :
    leaves (∑ i ∈ I, P i) A := by
  intro g
  rw [sum_apply,sum_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi g

variable [CompleteSpace B]
open Electron.Record.Cube (growth_rate changeRow changeRow_apply)

theorem Atom.change {n : ℕ} (h : Atom P d n A) (I : Finset J)
    (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hc : ∀ i j, Commute (P i) (P j)) (ha : ∀ i, Rate v (P i) r)
    (hf : Fits v f K) (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) (s : S) :
    ‖op (∑ i ∈ I, P i) A z f s - A s*f s‖ ≤ K*Real.exp (v s)*(6*r)*8^n*‖A‖ := by
  obtain ⟨⟨T,ht,hle⟩,_⟩ := h
  let N := I ∩ T
  let M := I \ T
  have he : ∑ i ∈ I, P i = (∑ i ∈ N, P i) + ∑ i ∈ M, P i := by
    exact (Finset.sum_inter_add_sum_sdiff I T P).symm
  have hq : leaves (∑ i ∈ M, P i) A :=
    leaves.sum _ fun i hi => hle i (Finset.mem_sdiff.mp hi).2
  have hp : Commute (∑ i ∈ N, P i) (∑ i ∈ M, P i) :=
    Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => hc i j
  have hv : N.card ≤ n := (Finset.card_le_card Finset.inter_subset_right).trans ht
  have hm : Rate v (∑ i ∈ N, P i) (n*r) :=
    (Rate.sum N fun i _ => ha i).mono (by gcongr)
  have hh := hm.conjugate (by positivity) (norm_le_pi_norm A) (norm_nonneg _) hf hk hz s
  have hg : Real.exp (2*(n*r))-1 ≤ 3*(2*r)*8^n := by
    apply growth_rate (by positivity) _ hr'
    nlinarith
  rw [he,remove hp hq]
  apply hh.trans
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ K*‖A‖)) (Real.exp_pos _).le).trans_eq
      (by ring)


theorem Cost.row (h : Cost P d A b) (I : Finset J)
    (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hc : ∀ i j, Commute (P i) (P j)) (ha : ∀ i, Rate v (P i) r)
    (hf : Fits v f K) (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) (s t : S) :
    ‖op (∑ i ∈ I, P i) A z f s‖ ≤
      K*Real.exp (v s)*(‖A t‖+(2/8^d+6*r)*b) := by
  have hq : ‖op (∑ i ∈ I, P i) A z f s - A s*f s‖ ≤ K*Real.exp (v s)*(6*r)*b := by
    refine h (changeRow (∑ i ∈ I, P i) z f s) _ (by positivity) ?_
    intro n X hx
    rw [changeRow_apply]
    exact Atom.change hx I hr hr' hc ha hf hk hz s
  have hs := (norm_le_norm_sub_add (A s) (A t)).trans (add_le_add (h.tail s t) le_rfl)
  have hm := (norm_mul_le (A s) (f s)).trans
    (mul_le_mul hs (hf s) (norm_nonneg _) ((norm_nonneg _).trans hs))
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hq hm).trans_eq (by ring))

end Hubbard.Flip

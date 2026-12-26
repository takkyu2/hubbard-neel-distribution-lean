module

public import Hubbard.PairRead

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)

abbrev signed (A : X → Operator X) (i : X) := (G.sign i:ℂ) • A i

def radiusSq (w : X → ℝ) (r : Space X) :=
  projection w mx r ^ 2 + projection w my r ^ 2 + projection w mz r ^ 2

def observedSq (w : X → ℝ) :=
  observable w (signed G (sx o)) ^ 2 + observable w (signed G (sy o)) ^ 2 +
  observable w (signed G (sz o)) ^ 2

def localSq (ψ : Ket X) (i : X) :=
  (ev ψ (signed G (sx o) i * signed G (sx o) i)).re +
  (ev ψ (signed G (sy o) i * signed G (sy o) i)).re +
  (ev ψ (signed G (sz o) i * signed G (sz o) i)).re

variable (w : X → ℝ)
@[fun_prop] theorem radiusSq_cont : Continuous (radiusSq w) := by unfold radiusSq;fun_prop

variable (hp : Mixed.Uniform p) (ψ : Ket X) (hn : mass ψ = 1)
include hp

theorem onsite (i : X) : 0 ≤ localSq G o ψ i :=
  add_nonneg (add_nonneg
    (self_square G o hp ψ mx cont_mx _ (xspin G o hp) i)
    (self_square G o hp ψ my cont_my _ (yspin G o hp) i))
    (self_square G o hp ψ mz cont_mz _ (orient_z G o hp) i)

include hn

theorem radial :
    (∫ r, radiusSq w r ∂outcomes G o ψ p) - (ev ψ (observedSq G o w)).re =
      ∑ i, w i ^ 2 * (9/4 - localSq G o ψ i) := by
  have : IsProbabilityMeasure (outcomes G o ψ p) := prob_outcomes G o ψ hp hn
  have hi (f : Space X → ℝ) (hf : Continuous f) : Integrable f (outcomes G o ψ p) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold radiusSq observedSq
  rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),ev_add,ev_add,
    Complex.add_re,Complex.add_re,add_sub_add_comm,add_sub_add_comm,
    second_identity G o hp ψ mx cont_mx _ (xspin G o hp) w hn,
    second_identity G o hp ψ my cont_my _ (yspin G o hp) w hn,
    second_identity G o hp ψ mz cont_mz _ (orient_z G o hp) w hn,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add,← mul_add,sub_add_sub_comm,sub_add_sub_comm,← integral_add
    (hi _ (by fun_prop)) (hi _ (by fun_prop)),← integral_add
    (hi _ (by fun_prop)) (hi _ (by fun_prop))]
  simp only [m_norm,integral_const,probReal_univ,one_smul,localSq,signed]

theorem radial_lower :
    (∫ r, radiusSq w r ∂outcomes G o ψ p) - 9/4 * (∑ i, w i ^ 2) ≤
      (ev ψ (observedSq G o w)).re := by
  rw [sub_le_comm,radial G o w hp ψ hn,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_comm (9/4:ℝ)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (onsite G o hp ψ i)) (sq_nonneg _)

omit hp hn in
theorem uniformWeights (A : X → Operator X) :
    observable (fun _ => (Fintype.card X : ℝ)⁻¹) (signed G A) = staggered G A := by
  simp only [observable,signed,staggered,average,size,Finset.smul_sum,
    Complex.ofReal_inv,Complex.ofReal_natCast]

def full : Space X → ℝ := radiusSq (fun _ => (Fintype.card X : ℝ)⁻¹)

theorem full_lower :
    (∫ r, full r ∂outcomes G o ψ p) - 9/(4*Fintype.card X) ≤ q G o ψ := by
  have h := radial_lower G o (fun _ => (Fintype.card X : ℝ)⁻¹) hp ψ hn
  simp only [observedSq,uniformWeights,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hx : 9/4 * (Fintype.card X * ((Fintype.card X:ℝ)⁻¹ ^ 2)) =
      9/(4*Fintype.card X) := by
    by_cases hi : (Fintype.card X:ℝ) = 0
    · simp [hi]
    field_simp
  rw [hx] at h
  exact h

omit hp hn in
theorem full_nonneg (r : Space X) : 0 ≤ full r :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem success (v : ℝ) :
    v * (outcomes G o ψ p).real {r | v ≤ full r} - 9/(4*Fintype.card X) ≤ q G o ψ := by
  have : IsProbabilityMeasure (outcomes G o ψ p) := prob_outcomes G o ψ hp hn
  have hc : Continuous (full (X:=X)) := radiusSq_cont _
  have hi : Integrable full (outcomes G o ψ p) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm := measurableSet_le (measurable_const (a:=v)) hc.measurable
  refine le_trans (sub_le_sub_right ?_ _) (full_lower G o hp ψ hn)
  rw [mul_comm,← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
  apply integral_mono ((integrable_const v).indicator hm) hi
  intro r
  by_cases h : v ≤ full r
  · simp [Set.indicator,h]
  simpa [Set.indicator,h] using full_nonneg r

end Readout
end Hubbard.Electron

module

public import Hubbard.FirstMode

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

open ChargeFlow
variable {L : ℕ} (he : Even (L+3))
local notation "Λ" => squareBox he
variable (ω : Ordering (Site L)) (i : Site L)
variable {T r ε b e : ℝ} {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open scoped ComplexOrder

variable {he ω i} {M : ℝ} {W : ℝ → Operator (Site L) →L[ℝ] E}


theorem normalized (hM : 0 < M)
    (hb : ∀ w : Path L, w.length ≤ q → ∀ t ∈ Set.Icc 0 T, ‖W t (nested ω Λ i w)‖ ≤ M * |b| ^ w.length)
    (hd : ∀ w : Path L, w.length < q → ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s => W s (nested ω Λ i w))
        (W t (bracket (K he ω r e) (nested ω Λ i w))) t)
    (ht : 0 ≤ T) (hr : |r| * price b q ≤ 1/8) :
    ‖W T (lower ω i - correction he ω i T r q)‖ ≤
      M * (Real.exp (-T/4) + (4*(|r| * price b q))^q) := by
  have h : Insertion he ω i (fun t => M⁻¹ • W t) (fun _ _ => 0) T r e 0 b q := by
    refine ⟨?_,by simp,?_⟩
    · intro w hw t hs
      rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hM]
      exact hb w hw t hs
    intro w hw t hs
    rw [add_zero]
    exact (hd w hw t hs).const_smul M⁻¹
  have hh := h.replace ht le_rfl hr
  rwa [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hM,Tree.err,mul_zero,add_zero] at hh

theorem first_pass (h : (K he ω r e).PosSemidef) (i : Site L)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) :
    ‖firstResidual he ω i T r * Flow.U (-(K he ω r e)) T‖ ≤ loss T r 2 := by
  rw [reset_eq,mul_assoc]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by rw [Matrix.l2_opNorm_conjTranspose];exact lower_norm ω i)).trans
      (pass_replace h i ht hr))

theorem first_vector {ψ : Ket (Site L)} (h : Ground Λ ω r 1 ψ) (i : Site L)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) :
    ‖Bound.vector (firstResidual he ω i T r *ᵥ ψ)‖ ≤ loss T r 2 := by
  rw [reset_eq,← Matrix.mulVec_mulVec]
  exact (Bound.vec_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by rw [Matrix.l2_opNorm_conjTranspose];exact lower_norm ω i)).trans
      (ground_replace h i ht hr))

theorem first_ground {ψ : Ket (Site L)} (h : Ground Λ ω r 1 ψ) (i : Site L)
    (hr : |r| * price 24 2 ≤ 1/8) :
    ‖Bound.vector ((bad i - r • outgoing he ω i) *ᵥ ψ)‖ ≤ (5760 * r)^2 := by
  let f (t : ℝ) := ‖Bound.vector ((bad i - (1-t) • r • outgoing he ω i) *ᵥ ψ)‖
  have hc : Continuous f := by
    unfold f Bound.vector
    fun_prop
  have hf := hc.continuousAt.tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero
  have he' : Tendsto (fun t : ℝ => Real.exp (-t/4)) atTop (𝓝 0) := by
    simp only [neg_div]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have hh : f 0 ≤ 0 + (4*(|r| * price 24 2))^2 :=
    le_of_tendsto_of_tendsto hf (he'.add_const _) (eventually_atTop.2 ⟨0,fun _ ht => first_vector h i ht hr⟩)
  simp only [f,sub_zero,one_smul,zero_add] at hh
  apply hh.trans_eq
  rw [mul_pow,mul_pow,sq_abs]
  norm_num [price]
  ring

theorem first_future (h : (K he ω r e).PosSemidef) (i : Site L)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) :
    ‖Flow.U (-(K he ω r e)) T * (firstResidual he ω i T r)ᴴ‖ ≤ loss T r 2 := by
  have ha : (Flow.U (-(K he ω r e)) T)ᴴ = Flow.U (-(K he ω r e)) T := by
    rw [Flow.U,← Matrix.star_eq_conjTranspose,NormedSpace.star_exp,star_smul,
      star_trivial,star_neg,Matrix.star_eq_conjTranspose,h.isHermitian.eq]
  have hb := first_pass h i ht hr
  rwa [← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_mul,ha] at hb

end Charge
end Hubbard.Electron

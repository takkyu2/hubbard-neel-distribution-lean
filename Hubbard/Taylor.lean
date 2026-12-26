module

public import Hubbard.OperatorNorm

@[expose] public section
noncomputable section
open Classical Filter Topology XY NormedSpace
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]
namespace Flow

def obs (ψ : Wave M) (A B : Op M) (t : ℝ) : ℝ := (ev (U A t *ᵥ ψ) B).re

def mean (ψ : Wave M) : Op M →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun B => (ev ψ B).re
      map_add' := fun B C => by simp only [ev_add,Complex.add_re]
      map_smul' := fun c B => by
        simp only [← Complex.coe_smul,ev_smul,Complex.re_ofReal_mul, RingHom.id_apply,smul_eq_mul] }
    (mass ψ) (fun B => by
      change ‖(ev ψ B).re‖ ≤ mass ψ * ‖B‖
      rw [Real.norm_eq_abs,mul_comm]
      exact (Complex.abs_re_le_norm _).trans (Bound.expectation ψ B))

theorem initial (ψ : Wave M) (A B : Op M) : obs ψ A B 0 = (ev ψ B).re := by
  rw [obs,zero,Matrix.one_mulVec]

theorem derivative (ψ : Wave M) {A : Op M} (ha : Aᴴ = -A) (B : Op M) (t : ℝ) :
    HasDerivAt (obs ψ A B) (obs ψ A (bracket B A) t) t := by
  have he (C : Op M) (s : ℝ) : obs ψ A C s = mean ψ (U (-A) s * C * U A s) := by
    rw [obs,ev_post,adj ha]
    rfl
  have hd := ((hasDerivAt_exp_smul_const (-A) t).mul_const B).mul
    (hasDerivAt_exp_smul_const' A t)
  have hid : exp (t • -A) * -A * B * exp (t • A) +
      exp (t • -A) * B * (A * exp (t • A)) = U (-A) t * bracket B A * U A t := by
    unfold U bracket
    noncomm_ring
  rw [show obs ψ A B = _ from funext (he B),he _ t]
  rw [hid] at hd
  exact (mean ψ).hasFDerivAt.comp_hasDerivAt t hd

end Flow
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY NormedSpace
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]
namespace Flow

theorem remainder {f g : ℝ → ℝ} {C : ℝ} (hg : ∀ s, HasDerivAt f (g s) s)
    (h0 : f 0 = 0) (hc : 0 ≤ C) (k : ℕ)
    (hb : ∀ s, 0 ≤ s → |g s| ≤ C * s^k) (t : ℝ) (ht : 0 ≤ t) :
    |f t| ≤ C * t^(k+1) := by
  rcases ht.eq_or_lt with h|h
  · simp [← h,h0]
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  rw [h0,sub_zero,sub_zero,eq_div_iff h.ne'] at he
  rw [← he,abs_mul,abs_of_nonneg ht,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hb s hs.1.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1.le hs.2.le k) hc)) ht

variable {ψ : Wave M} {A : Op M} (hn : mass ψ = 1) (ha : Aᴴ = -A)

include hn ha in
theorem bounded (B : Op M) (s : ℝ) : |obs ψ A B s| ≤ ‖B‖ :=
  (Complex.abs_re_le_norm _).trans (Bound.unit ((act_norm (gate ha s) ψ).trans hn) _)

include hn ha in
theorem shift (B : Op M) {C : ℝ} (hb : ‖bracket B A‖ ≤ C) (t : ℝ) (ht : 0 ≤ t) :
    |obs ψ A B t - (ev ψ B).re| ≤ C * t^1 := by
  apply remainder (f:=fun s => obs ψ A B s - (ev ψ B).re)
    (g:=obs ψ A (bracket B A)) _ _ ((norm_nonneg _).trans hb) 0 _ t ht
  · intro s
    exact (derivative ψ ha B s).sub_const _
  · rw [initial,sub_self]
  intro s _
  rw [pow_zero,mul_one]
  exact (bounded hn ha _ s).trans hb

include hn ha in
theorem first (B : Op M) {C : ℝ} (hb : ‖bracket (bracket B A) A‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    |obs ψ A B t - (ev ψ B).re - t * (ev ψ (bracket B A)).re| ≤ C * t^2 := by
  apply remainder (f:=fun s => obs ψ A B s - (ev ψ B).re - s * (ev ψ (bracket B A)).re)
    (g:=fun s => obs ψ A (bracket B A) s - (ev ψ (bracket B A)).re)
    _ _ ((norm_nonneg _).trans hb) 1 (fun s => shift hn ha _ hb s) t ht
  · intro s
    simpa only [one_mul] using! ((derivative ψ ha B s).sub_const (ev ψ B).re).sub
      ((hasDerivAt_id' s).mul_const (ev ψ (bracket B A)).re)
  simp [initial]

include hn ha in
theorem second (B : Op M) {C : ℝ} (hb : ‖bracket (bracket (bracket B A) A) A‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    |obs ψ A B t - (ev ψ B).re - t * (ev ψ (bracket B A)).re -
      t^2 / 2 * (ev ψ (bracket (bracket B A) A)).re| ≤ C * t^3 := by
  let b := (ev ψ B).re
  let c := (ev ψ (bracket B A)).re
  let d := (ev ψ (bracket (bracket B A) A)).re
  apply remainder (f:=fun s => obs ψ A B s - b - s*c - s^2/2*d)
    (g:=fun s => obs ψ A (bracket B A) s - c - s*d)
    _ _ ((norm_nonneg _).trans hb) 2 (fun s => first hn ha _ hb s) t ht
  · intro s
    have he : HasDerivAt (fun r : ℝ => r^2/2*d) (s*d) s := by
      convert (((hasDerivAt_id' s).pow 2).div_const 2).mul_const d using 1
      norm_num
    simpa only [one_mul] using! (((derivative ψ ha B s).sub_const b).sub ((hasDerivAt_id' s).mul_const c)).sub he
  simp [initial,b]

end Flow
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY NormedSpace
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]
namespace Flow

theorem negative_right (B A : Op M) : bracket B (-A) = -bracket B A := by unfold bracket; noncomm_ring
theorem negative_left (B A : Op M) : bracket (-B) A = -bracket B A := by unfold bracket; noncomm_ring

theorem ev_negative (ψ : Wave M) (B : Op M) : ev ψ (-B) = -ev ψ B := by
  simpa using ev_smul ψ (-1) B

theorem reverse_second {ψ : Wave M} {A : Op M} (hn : mass ψ = 1) (ha : Aᴴ = -A)
    (B : Op M) {C : ℝ} (hb : ‖bracket (bracket (bracket B A) A) A‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    |obs ψ (-A) B t - (ev ψ B).re + t * (ev ψ (bracket B A)).re -
      t^2/2 * (ev ψ (bracket (bracket B A) A)).re| ≤ C * t^3 := by
  have hh : (-A)ᴴ = -(-A) := by simp [ha]
  have hc : ‖bracket (bracket (bracket B (-A)) (-A)) (-A)‖ ≤ C := by
    simpa only [negative_right,negative_left,neg_neg,norm_neg] using hb
  simpa only [negative_right,negative_left,neg_neg,ev_negative,Complex.neg_re,mul_neg,sub_neg_eq_add]
    using second hn hh B hc t ht

end Flow
end Hubbard.Electron

module

public import Hubbard.Support
public import Hubbard.Motion

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Support

open Record
variable {L : ℕ} (he : Even (L+3)) {o : Ordering (Site L)} (t u e : ℝ)

def rate (t u : ℝ) := 8*(4*|t|+|u|)

theorem rate_nonneg : 0 ≤ rate t u := by unfold rate; positivity

theorem nested (n k : ℕ) {S : Finset (Site L)} {M : Operator (Site L)}
    (h : In o S M) (hs : S.card ≤ k+1) :
    ‖(Motion.adjoint (-Current.shifted (squareBox he) o t u e)^n) M‖ * k.factorial ≤
      ‖M‖ * (rate t u)^n * (k+n).factorial := by
  induction n generalizing S M k with
  | zero => simp
  | succ n ih =>
    let A := -Current.shifted (squareBox he) o t u e
    let J := 4*|t|+|u|
    have hj : 0 ≤ J := by unfold J; positivity
    have hr := rate_nonneg t u
    let B (p : Exchange.Bond L) := bracket (term o t u p.1 (Exchange.tip (squareBox he) p)) M
    have hp (p) (hm : p ∈ touch he S) :
        ‖(Motion.adjoint A ^ n) (B p)‖ * (↑(k+1).factorial : ℝ) ≤
          2*J*‖M‖*(rate t u)^n*(k+1+n).factorial := by
      obtain ⟨T,ht,ht'⟩ := nearby he h hm t u
      exact (ih (k+1) ht' (ht.trans (Nat.add_le_add_right hs 1))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Bound.comm (term_bound o t u _ _) le_rfl) (by positivity)) (by positivity))
    have hcard : ((touch he S).card : ℝ) ≤ ((k:ℝ)+1)*4 := by
      exact_mod_cast (touch_le he S).trans (Nat.mul_le_mul_right 4 hs)
    rw [pow_succ,mul_apply_eq_comp]
    change ‖(Motion.adjoint A ^ n) (bracket A M)‖ * _ ≤ _
    rw [show bracket A M = ∑ p ∈ touch he S, B p from restrict he h t u e,map_sum]
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (k:ℝ)+1 by positivity)).mp
    rw [mul_assoc,show (k.factorial:ℝ)*(k+1) = ↑(k+1).factorial by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm]]
    calc
      _ ≤ (∑ p ∈ touch he S, ‖(Motion.adjoint A ^ n) (B p)‖) * (↑(k+1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)
      _ ≤ ∑ _p ∈ touch he S, (2*J*‖M‖*(rate t u)^n*(k+1+n).factorial) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hp
      _ ≤ ((k:ℝ)+1)*4*(2*J*‖M‖*(rate t u)^n*(k+1+n).factorial) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by
        rw [show k+1+n = k+(n+1) by omega,pow_succ]
        unfold rate J
        ring

theorem one_site (o : Ordering (Site L)) (i : Site L) (s : Bool) :
    Motion.Growth (-Current.shifted (squareBox he) o t u e) (single o i s) 2 (rate t u) := by
  intro n
  have h := nested he t u e n 0 (single_site o (Finset.mem_singleton_self i) s) (by simp)
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,zero_add] at h
  have hr := rate_nonneg t u
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (single_bound _ _ _) (by positivity)) (by positivity))

theorem gate_le {U : Operator X} (h : IsGate U) (A : Operator X) :
    ‖act U A‖ ≤ ‖A‖ :=
  (Bound.mul (Bound.mul (Bound.gate h.adj).le (le_refl ‖A‖)) (Bound.gate h).le).trans_eq
    (by ring)

theorem gate_eq {U : Operator X} (h : IsGate U) (A : Operator X) :
    ‖act U A‖ = ‖A‖ := by
  refine (gate_le h A).antisymm ?_
  simpa only [Current.move_back h] using gate_le h.adj (act U A)

theorem gate_ad {U : Operator X} (h : IsGate U) (A V : Operator X) (n : ℕ) :
    act U ((Motion.adjoint A ^ n) V) = (Motion.adjoint (act U A) ^ n) (act U V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,Motion.ad_apply,
      Motion.ad_apply,act_sub,h.act_mul,h.act_mul,ih]

theorem clock (p : Site L × Bool) :
    Motion.Growth (-generator (squareBox he) t u e)
      ((-(u:ℂ)) • cp (pin p.1 p.2)) (2*|u|) (rate t u) := by
  intro n
  have hh := shiba_gate (squareBox he) (spinOrder _)
  rw [← gate_eq hh,gate_ad hh,act_smul,pin_single,show ∀ U V : Operator (Site L),
    act U (-V) = -act U V by intros; simp only [act,mul_neg,neg_mul],Current.shift_ring,
    map_smul,norm_smul,norm_neg,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (one_site he t u e (spinOrder _) p.1 p.2 n)
    (abs_nonneg u)).trans_eq (by ring)

end Support
end Hubbard.Electron

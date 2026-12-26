module

public import Hubbard.InsertMode
public import Hubbard.ProductLimit
public import Hubbard.Center
public import Hubbard.Transport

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

def pass (A : Operator X) (T t : ℝ) : Operator X →L[ℝ] Operator X :=
  ContinuousLinearMap.mulLeftRight ℝ _ (Flow.U (-A) (T-t)) (Flow.U (-A) t)

theorem pass_apply (A : Operator X) (T t : ℝ) (B : Operator X) :
    pass A T t B = Flow.U (-A) (T-t) * B * Flow.U (-A) t := by
  rfl

theorem pass_bound {A : Operator X} (ha : A.PosSemidef) {T t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (B : Operator X) :
    ‖pass A T t B‖ ≤ ‖B‖ := by
  rw [pass_apply]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (contraction_time ha ht.1)).trans ((norm_mul_le ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (contraction_time ha (sub_nonneg.mpr ht.2)))))

theorem pass_deriv (A B : Operator X) (T t : ℝ) :
    HasDerivAt (fun s => pass A T s B) (pass A T t (bracket A B)) t := by
  have h : HasDerivAt (fun s => Flow.U (-A) (T-s)) (Flow.U (-A) (T-t) * A) t := by
    simpa only [Flow.U,neg_smul,one_smul,mul_neg,neg_neg,Function.comp_def]
      using (hasDerivAt_exp_smul_const (-A) (T-t)).scomp t ((hasDerivAt_id' t).const_sub T)
  have hg := (h.mul_const B).mul (hasDerivAt_exp_smul_const' (-A) t)
  have hm (D F : Operator X) : D * A * B * F + D * B * (-A * F) = D * bracket A B * F := by
    unfold bracket
    noncomm_ring
  rw [hm] at hg
  exact hg

variable {he ω}

theorem inserted (h : (K he ω r e).PosSemidef) (i : Site L) (T : ℝ) (q : ℕ) :
    Insertion he ω i (pass (K he ω r e) T) (fun _ _ => 0) T r e 0 24 q := by
  refine ⟨?_,by simp,?_⟩
  · intro w _ t ht
    rw [abs_of_pos (by norm_num : (0:ℝ)<24)]
    exact (pass_bound h ht _).trans (nested_bound ω Λ i w)
  intro w _ t _
  rw [add_zero]
  exact pass_deriv ..

theorem at_bottom {ψ : Ket (Site L)} (h : Ground Λ ω r 1 ψ) :
    (K he ω r (energy Λ ω r 1 ψ)).PosSemidef := by
  obtain ⟨U,hu⟩ := moved (spinOrder _) ω (Equiv.refl _)
  have hh := (hu.ground (.refl Λ) r 1 ψ).mpr h
  have hp := (hh.centered_psd zero_lt_one).conjTranspose_mul_mul_same U
  change Matrix.PosSemidef (act U _) at hp
  rw [act_sub,centered,act_sub,hu.ham (.refl Λ),act_smul,act_sub,act_add,
    hu.totalN,hu.totalN,act_smul,hu.gate.one,act_smul,hu.energy (.refl Λ),hu.gate.one] at hp
  exact hp

def loss (T r : ℝ) (q : ℕ) := Real.exp (-T/4) + (4*(|r| * price 24 q))^q

/-- Uniform in the volume and in the input vector. -/
theorem pass_replace (h : (K he ω r e).PosSemidef) (i : Site L)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) :
    ‖(lower ω i - correction he ω i T r q) * Flow.U (-(K he ω r e)) T‖ ≤
      loss T r q := by
  have hh := (inserted h i T q).replace ht le_rfl hr
  rwa [pass_apply,sub_self,Flow.zero,one_mul,Tree.err,mul_zero,add_zero] at hh

theorem ground_replace {ψ : Ket (Site L)} (h : Ground Λ ω r 1 ψ) (i : Site L)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) :
    ‖Bound.vector ((lower ω i - correction he ω i T r q) *ᵥ ψ)‖ ≤ loss T r q := by
  let A := K he ω r (energy Λ ω r 1 ψ)
  have hz : -A *ᵥ ψ = 0 := by
    rw [Matrix.neg_mulVec,show A *ᵥ ψ = 0 from h.centered_eq,neg_zero]
  have hh := Bound.vec_mul ((lower ω i - correction he ω i T r q) * Flow.U (-A) T) ψ
  rw [← Matrix.mulVec_mulVec,Flow.fixes hz,Bound.vec_unit h.1,mul_one] at hh
  exact hh.trans (pass_replace (at_bottom h) _ ht hr)

end Charge
end Hubbard.Electron

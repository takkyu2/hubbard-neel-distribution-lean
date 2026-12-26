module

public import Hubbard.FlashSeat
public import Hubbard.TwinHeat

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}

variable {M : ℕ}



theorem single_positive (o : Ordering X) (i : X) (s : Bool) : (single o i s).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (single o i s)
  rwa [proj_self,proj_table,ite_eq_left rfl] at h

theorem Duo.positive (hd : Duo o x y A) : A.PosSemidef := by
  cases hd with
  | first => exact single_positive ..
  | second => exact single_positive ..
  | both => exact (single_positive ..).add (single_positive ..)

def spur (H D : Operator X) (a s : ℝ) : Operator X →L[ℝ] Operator X :=
  ContinuousLinearMap.mulLeftRight ℝ _ (heat H (a-s)) (heat (H+D) s)

theorem spur_apply (H D A : Operator X) (a s : ℝ) :
    spur H D a s A = heat H (a-s) * A * heat (H+D) s := rfl

theorem spur_zero (H D A : Operator X) (a : ℝ) :
    spur H D a 0 A = heat H a * A := by
  rw [spur_apply,sub_zero,show heat (H+D) 0 = 1 from Flow.zero _,mul_one]

theorem spur_deriv (H D A : Operator X) (a s : ℝ) :
    HasDerivAt (fun t => spur H D a t A) (spur H D a s (kick H D A)) s := by
  have h : HasDerivAt (fun t => heat H (a-t)) (heat H (a-s) * H) s := by
    simpa only [heat,Flow.U,neg_smul,one_smul,mul_neg,neg_neg,Function.comp_def]
      using (hasDerivAt_exp_smul_const (-H) (a-s)).scomp s ((hasDerivAt_id' s).const_sub a)
  have h' : HasDerivAt (heat (H+D)) (-(H+D) * heat (H+D) s) s :=
    hasDerivAt_exp_smul_const' (-(H+D)) s
  convert (h.mul_const A).mul h' using 1
  · rfl
  rw [spur_apply,kick,bracket]
  noncomm_ring



theorem spur_flash (hk : (H₀).PosSemidef) (hd : D.PosSemidef)
    (hξ : 0 ≤ ξ) (hs : 2*ξ ≤ s₀) (hΨ : ∀ A, ‖Ψ A‖ ≤ ‖A‖) :
    Flash he ω Ω ξ r e D (fun z => Ψ.comp (spur H₀ D s₀ (ξ*z))) := by
  constructor
  · intro z hz d V hV
    have hr : ξ*z ≤ s₀ := (mul_le_mul_of_nonneg_left hz.2 hξ).trans ((mul_comm ξ 2).le.trans hs)
    refine (hΨ (spur H₀ D s₀ (ξ*z) V)).trans ?_
    rw [spur_apply]
    exact (Bound.mul (Bound.mul (contraction_time hk (sub_nonneg.mpr hr)) hV.norm)
      (contraction_time (hk.add hd) (mul_nonneg hξ hz.1))).trans (by norm_num)
  intro z _ _ A _
  have hh := (spur_deriv H₀ D A s₀ (ξ*z)).scomp z ((hasDerivAt_id' z).const_mul ξ)
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,map_smul,mul_one]
    using! Ψ.hasFDerivAt.comp_hasDerivAt z hh



theorem spur_seat (hk : (H₀).PosSemidef) (hΨ : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (hξ : 0 ≤ ξ) (hs : 2*ξ ≤ s₀)
    (hb : 2*ξ * kickCost (Halo.grow Y (n+N+1)) r ≤ 1)
    (hx : x₀ ∈ Halo.grow Y n) (hy : y₀ ∈ Halo.grow Y n)
    (hc : ∀ D, Duo ω x₀ y₀ D → ∀ z ∈ Icc 0 2,
      ‖Ψ (heat H₀ (s₀-ξ*z) * heat (H₀+D) (ξ*z))‖ ≤ c) :
    2*ξ^2 * ‖Ψ (heat H₀ s₀ * seat ω x₀ y₀)‖ ≤ 3 * flashCost N c := by
  let W := Ψ.comp (ContinuousLinearMap.mul ℝ _ (heat H₀ s₀))
  suffices Flashes he ω (Halo.grow Y (n+N+1)) ξ r e c x₀ y₀ W from
    this.seat_bound hξ hb le_rfl hx hy
  intro D hd
  refine ⟨_,?_,spur_flash hk hd.positive hξ hs hΨ,?_⟩
  · ext1 A
    rw [mul_zero,ContinuousLinearMap.comp_apply,spur_zero]
    rfl
  intro z hz
  rw [ContinuousLinearMap.comp_apply,spur_apply,mul_one]
  exact hc D hd z hz


end Charge
end Hubbard.Electron

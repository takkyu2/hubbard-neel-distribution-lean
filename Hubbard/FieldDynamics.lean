module

public import Hubbard.SpurHeat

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

variable {Gm : ℝ → Operator (Site L)}



theorem heat_add_limit (H D : Operator X) (s : ℝ) :
    Tendsto (fun n : ℕ => (heat H ((n:ℝ)⁻¹*s) * heat D ((n:ℝ)⁻¹*s))^n)
      atTop (𝓝 (heat (H+D) s)) := by
  have h (A : Operator X) : HasDerivAt (fun v : ℝ => heat A (v*s)) (s • (-A)) 0 := by
    simpa [heat,Flow.U,smul_smul] using
      hasDerivAt_exp_smul_const (s • (-A)) (0:ℝ)
  have hd : HasDerivAt (fun v : ℝ => heat H (v*s) * heat D (v*s)) (s • (-(H+D))) 0 := by
    simpa [heat,Flow.U,smul_add,neg_add,add_comm] using! (h H).mul (h D)
  exact ProductLimit.product hd (by simp [heat,Flow.U])

theorem heat_add_bound {H D : Operator X} (hk : H.PosSemidef)
    (hd : ∀ t : ℝ, 0 ≤ t → ‖heat D t‖ ≤ 1) (hs : 0 ≤ s₀) :
    ‖heat (H+D) s₀‖ ≤ 1 := by
  refine le_of_tendsto (heat_add_limit H D s₀).norm (Eventually.of_forall fun n => ?_)
  have ht : 0 ≤ (n:ℝ)⁻¹*s₀ := by positivity
  exact (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _)
    ((Bound.mul (contraction_time hk ht) (hd _ ht)).trans (by norm_num)))



theorem heat_deriv_l (H : Operator X) (s : ℝ) :
    HasDerivAt (heat H) (-H * heat H s) s := hasDerivAt_exp_smul_const' (-H) s

theorem heat_deriv_r (H : Operator X) (s : ℝ) :
    HasDerivAt (heat H) (heat H s * -H) s := hasDerivAt_exp_smul_const (-H) s

theorem heat_reduce_l (H : Operator X) (b s : ℝ) :
    HasDerivAt (fun z => heat H (b-z)) (H * heat H (b-s)) s := by
  simpa only [Function.comp_def,neg_mul,neg_smul,one_smul,neg_neg] using!
    (heat_deriv_l H (b-s)).scomp s ((hasDerivAt_id' s).const_sub b)

theorem heat_reduce_r (H : Operator X) (b s : ℝ) :
    HasDerivAt (fun z => heat H (b-z)) (heat H (b-s) * H) s := by
  simpa only [Function.comp_def,mul_neg,neg_smul,one_smul,neg_neg] using!
    (heat_deriv_r H (b-s)).scomp s ((hasDerivAt_id' s).const_sub b)



theorem spur_variable (H D A : Operator X) (a v s : ℝ) :
    HasDerivAt (fun z => spur H D a z (A * heat D (v-z)))
      (spur H D a s (bracket H (A * heat D (v-s)))) s := by
  have ht := ((heat_reduce_r H a s).mul ((heat_reduce_r D v s).const_mul A)).mul
    (heat_deriv_l (H+D) s)
  have hh (P Q R : Operator X) :
      (P * H * (A*Q) + P * (A*(Q*D))) * R + P * (A*Q) * (-(H+D)*R) =
        P * bracket H (A*Q) * R := by
    unfold bracket
    noncomm_ring
  simp only [Pi.mul_apply,hh] at ht
  exact ht

theorem field_variable (H D A : Operator X) (b t s : ℝ) (z : ℂ) :
    HasDerivAt (fun u => A * heat (H+D) u * (z • heat D (t-u)) * heat H (b-u))
      (-(A * heat (H+D) s * bracket H (z • heat D (t-s)) * heat H (b-s))) s := by
  have ht := (((heat_deriv_r (H+D) s).const_mul A).mul
    ((heat_reduce_l D t s).const_smul z)).mul (heat_reduce_l H b s)
  have hh (P Q R : Operator X) :
      (A * (P * -(H+D)) * Q + A * P * (D*Q)) * R + A*P*Q*(H*R) =
        -(A * P * bracket H Q * R) := by
    unfold bracket
    noncomm_ring
  simp only [Pi.mul_apply,Pi.smul_apply] at ht
  rw [← Matrix.mul_smul D z,hh] at ht
  exact ht


end Charge
end Hubbard.Electron

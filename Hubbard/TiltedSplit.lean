module

public import Hubbard.FieldDynamics
public import Hubbard.NoTransport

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



def tilted (H D : Operator X) (a b s : ℝ) : Operator X →L[ℝ] Operator X :=
  ContinuousLinearMap.mulLeftRight ℝ _ (heat H a * heat (H+D) s) (heat H (b-s))

theorem tilted_apply (H D A : Operator X) (a b s : ℝ) :
    tilted H D a b s A = heat H a * heat (H+D) s * A * heat H (b-s) := rfl

theorem tilted_zero (H D : Operator X) (a b : ℝ) :
    tilted H D a b 0 = surround H a b := by
  ext1 A
  rw [tilted_apply,show heat (H+D) 0 = 1 from Flow.zero _,mul_one,sub_zero]
  rfl

def tiltSlot (H D B : Operator X) (a b v s : ℝ) : Operator X →L[ℝ] Operator X :=
  ((ContinuousLinearMap.mul ℝ _).flip (B * heat H (b-v))).comp (spur H D (a+v) s)

theorem tiltSlot_apply (H D A B : Operator X) (a b v s : ℝ) :
    tiltSlot H D B a b v s A = heat H (a+v-s) * A * heat (H+D) s * (B * heat H (b-v)) := rfl



theorem split_tilted (hk : (H₀).PosSemidef)
    (hd : ∀ z : ℝ, 0 ≤ z → ‖heat D z‖ ≤ 1)
    (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) (hs : T ≤ s₀) (hv : v ≤ t₀) :
    MaskedSplit he ω Y n q v T r e (loss T r q) (heat D)
      (Ψ.comp (tilted H₀ D s₀ t₀ v)) (Ψ.comp (surround H₀ (s₀+v) (t₀-v))) := by
  intro k _ V hV
  refine ⟨fun s => Ψ.comp (tiltSlot H₀ D V s₀ t₀ v s),?_,?_,?_⟩
  · have hw := (Bound.mul hV.boundary.2.1 (contraction_time hk (sub_nonneg.mpr hv))).trans
      (by norm_num : (1:ℝ)*1 ≤ 1)
    constructor
    · intro s h d B hB
      rw [ContinuousLinearMap.comp_apply,tiltSlot_apply]
      have hp := contraction_time hk (show 0 ≤ s₀+v-s by linarith [h.2])
      exact (hf _).trans ((Bound.mul (Bound.mul (Bound.mul hp hB.boundary.2.1)
        (heat_add_bound hk hd h.1)) hw).trans (by norm_num))
    · intro s h
      apply Clears.from_right hk ht hr
      intro A
      rw [backwards_apply,ContinuousLinearMap.comp_apply,tiltSlot_apply]
      have ha : ‖heat H₀ (s₀+v-s) * Aᴴ‖ ≤ ‖A * heat H₀ T‖ :=
        reverse_cost (heat_adj hk _) (later hk (by linarith [h.2] : T ≤ s₀+v-s) A)
      exact (hf _).trans ((Bound.mul (Bound.mul ha (heat_add_bound hk hd h.1)) hw).trans_eq
        (by ring))
    intro a _ s _ d B _
    exact Ψ.hasFDerivAt.comp_hasDerivAt s ((spur_variable H₀ D B (s₀+v) a s).mul_const
      (V * heat H₀ (t₀-v)))
  · intro A
    rw [ContinuousLinearMap.comp_apply,tiltSlot_apply,sub_zero,
      show heat (H₀+D) 0 = 1 from Flow.zero _,mul_one,ContinuousLinearMap.comp_apply]
    change _ = Ψ (heat H₀ (s₀+v) * (A * V) * heat H₀ (t₀-v))
    simp only [mul_assoc]
  rw [ContinuousLinearMap.comp_apply,tiltSlot_apply,ContinuousLinearMap.comp_apply,
    tilted_apply,add_sub_cancel_right,mul_one,mul_assoc _ V]


end Charge
end Hubbard.Electron

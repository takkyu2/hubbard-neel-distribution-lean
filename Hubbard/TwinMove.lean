module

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {B₁ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  (Φ : E →L[ℝ] B₁)



omit [CompleteSpace E] in
theorem Corridor.post (h : Corridor he ω Ω t T r e δ q Z) (hf : ∀ A, ‖Φ A‖ ≤ ‖A‖) :
    Corridor he ω Ω t T r e δ q (fun z => Φ.comp (Z z)) := by
  constructor
  · exact fun s hs _ _ ha => (hf _).trans (h.bound s hs _ _ ha)
  · intro s hs p hp k B hB
    exact (hf _).trans (h.clean s hs p hp k B hB)
  exact fun s hs _ _ ha => Φ.hasFDerivAt.comp_hasDerivAt s (h.evolve s hs _ _ ha)


open scoped ComplexOrder
variable {s₀ t₀ : ℝ} {Ψ : Operator (Site L) →L[ℝ] E}
  {U : Operator (Site L)}


/-- A fixed left slot, and a second slot moving into the free time on
its right. The order is the time order in the matrix product. -/
def movingRight (H U : Operator X) (s t b u z : ℝ) : Operator X →L[ℝ] Operator X :=
  (ContinuousLinearMap.mul ℝ _ (heat H (s-t) * U)).comp (surround H (t+u*z) (b+u-u*z))

theorem movingRight_apply (H U V : Operator X) (s t b u z : ℝ) :
    movingRight H U s t b u z V =
      heat H (s-t) * U * (heat H (t+u*z) * V * heat H (b+u-u*z)) := rfl

theorem movingRight_zero (H U : Operator X) (s t b u : ℝ) :
    movingRight H U s t b u 0 = twin H s (b+u) t U := by
  ext1 V
  simp only [movingRight_apply,twin_apply,mul_zero,add_zero,sub_zero,mul_assoc]

omit [CompleteSpace E] in
theorem movingRight_stage (hk : (H₀).PosSemidef) (hT : 0 ≤ T)
    (hs : t ≤ s₀) (ht : T ≤ t) (hb : T ≤ t₀) (hu : 0 ≤ u)
    (hU : ‖U‖ ≤ 1) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖) :
    Stage he ω (fun z => backwards (Ψ.comp (movingRight H₀ U s₀ t t₀ u z))) m N T r e u := by
  let A := heat H₀ (s₀-t) * U
  let G := Ψ.comp (backPanel A 1)
  have hg : ∀ B, ‖G B‖ ≤ ‖B‖ := by
    intro B
    refine (hf _).trans (backPanel_bound ?_ (by simp) B)
    exact (Bound.mul (contraction_time hk (sub_nonneg.mpr hs)) hU).trans (by norm_num)
  have heq : (fun z => backwards (Ψ.comp (movingRight H₀ U s₀ t t₀ u z))) =
      fun z => G.comp (drift H₀ t₀ t u z) := by
    funext z
    ext1 B
    rw [backwards_apply,ContinuousLinearMap.comp_apply,movingRight_apply,
      ContinuousLinearMap.comp_apply,drift_eq]
    change _ = Ψ (A * (_ * B * _)ᴴ * 1)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,heat_adj hk,heat_adj hk,mul_one,
      ← mul_assoc (heat H₀ (t+u*z))]
  rw [heq]
  exact (drift_stage hk hT hb ht hu).post G hg



theorem movingRight_sample (hk : (H₀).PosSemidef) (hT : 0 ≤ T)
    (hr : |r| * price 24 q ≤ 1/8)
    (hs : t ≤ s₀) (ht : T ≤ t) (hb : T ≤ t₀) (hu : 0 ≤ u)
    (hU : ‖U‖ ≤ 1) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖) :
    SampleRight he ω Y n N q u T r e (loss T r q) (Ψ.comp (twin H₀ s₀ (t₀+u) t U))
      (fun z => Ψ.comp (movingRight H₀ U s₀ t t₀ u z)) := by
  have hbound (A : Operator (Site L)) :
      ‖Ψ (twin H₀ s₀ (t₀+u) t U A)‖ ≤ ‖surround H₀ t (t₀+u) A‖ := by
    refine (hf _).trans ?_
    rw [twin_apply,mul_assoc _ (heat H₀ t),mul_assoc (heat H₀ (s₀-t) * U)]
    exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((Bound.mul (contraction_time hk (sub_nonneg.mpr hs)) hU).trans (by norm_num)))
  have hc := Clears.from_surround (Ω:=Halo.grow Y (n+1+q)) (W:=Ψ.comp (twin H₀ s₀ (t₀+u) t U))
    hk hT hr ht (hb.trans (le_add_of_nonneg_right hu)) hbound
  refine ⟨?_,hc.1,hc.2,(movingRight_stage hk hT hs ht hb hu hU hf).sample_rate⟩
  rw [movingRight_zero]



def viewTwin (Ψ : Operator (Site L) →L[ℝ] E) (H : Operator (Site L)) (s b z : ℝ) :=
  (ContinuousLinearMap.compL ℝ (Operator (Site L)) _ _ Ψ).comp (twin H s b z)

omit [CompleteSpace E] in
theorem viewTwin_apply (Ψ : Operator (Site L) →L[ℝ] E) (H : Operator (Site L)) (s b z : ℝ)
    (A : Operator (Site L)) : viewTwin Ψ H s b z A = Ψ.comp (twin H s b z A) := rfl

omit [CompleteSpace E] in
theorem viewTwo (hk : (H₀).PosSemidef) (ht : 0 ≤ T)
    (hr : |r| * price 24 q ≤ 1/8) (hl : T+t ≤ s₀) (hu : 0 ≤ t₀)
    (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖) :
    TwoSlots he ω Ω t T r e (loss T r q) q (Ψ.comp (surround H₀ s₀ t₀))
      (viewTwin Ψ H₀ s₀ t₀) := by
  have h := two_heat (Ω:=Ω) hk ht hr hl hu
  constructor
  · exact fun A B => congrArg Ψ (h.origin A B)
  intro k B hB
  exact (h.move k B hB).post Ψ hf


end Charge
end Hubbard.Electron

module

public import Hubbard.Limits
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

namespace Angular

variable {D : Type} [TopologicalSpace D] [CompactSpace D]

section
variable [MeasurableSpace D] [OpensMeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]

theorem integrable (f : C(D,ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def E : C(D,ℝ) →L[ℝ] ℝ :=
  let L : C(D,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f g => integral_add (integrable μ f) (integrable μ g)
    map_smul' := fun c f => integral_smul c (fun x => f x) }
  L.mkContinuous 1 fun f => by
    simpa [L] using norm_integral_le_of_norm_le_const (μ := μ) (f := fun i => f i)
      (ae_of_all _ f.norm_coe_le_norm)

@[simp] theorem E_apply (f : C(D,ℝ)) : E μ f = ∫ x, f x ∂μ := rfl
end

/-- Two rotations determine every projection moment. No differentiability of
the probability measure, and no density on the sphere, is needed. -/
structure Invariant (E : C(D,ℝ) →L[ℝ] ℝ) (X Y Z : C(D,ℝ)) (r : ℝ) : Prop where
  unit : E 1 = 1
  sphere : X^2 + Y^2 + Z^2 = r^2 • (1 : C(D,ℝ))
  tilt : ∀ (t : ℝ) (n : ℕ), E ((Real.cos t • X - Real.sin t • Z) *
    (Real.sin t • X + Real.cos t • Z)^n) = E (X * Z^n)
  quarter : ∀ n : ℕ, E (X^2 * Z^n) = E (Y^2 * Z^n)

variable {L : C(D,ℝ) →L[ℝ] ℝ} {X Y Z : C(D,ℝ)} {r : ℝ}

theorem Invariant.infinitesimal (h : Invariant L X Y Z r) (n : ℕ) :
    L (Z^(n+1)) = (n:ℝ) * L (X^2 * Z^(n-1)) := by
  let f (t : ℝ) := Real.cos t • X - Real.sin t • Z
  let g (t : ℝ) := Real.sin t • X + Real.cos t • Z
  have hf : HasDerivAt f (-Z) 0 := by
    simpa [f] using! (((Real.hasDerivAt_cos 0).smul_const X).sub ((Real.hasDerivAt_sin 0).smul_const Z))
  have hg : HasDerivAt g X 0 := by
    simpa [g] using! (((Real.hasDerivAt_sin 0).smul_const X).add ((Real.hasDerivAt_cos 0).smul_const Z))
  have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf.mul (hg.pow n))
  have hh : (L ∘ (f * g^n)) = fun _ => L (X * Z^n) := funext fun t => h.tilt t n
  have he : L (-Z * g 0 ^ n + f 0 * (↑n * g 0 ^ (n-1) * X)) = 0 :=
    hd.unique (hh.symm ▸ hasDerivAt_const _ _)
  have ha : -Z * g 0 ^ n + f 0 * (↑n * g 0 ^ (n-1) * X) =
      (n:ℝ) • (X^2 * Z^(n-1)) - Z^(n+1) := by
    simp only [f,g,Real.sin_zero,Real.cos_zero,zero_smul,one_smul,sub_zero,zero_add]
    rw [show (n:ℝ) • (X^2 * Z^(n-1)) = (n:C(D,ℝ)) * (X^2 * Z^(n-1)) by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]]
    ring
  rw [ha,map_sub,map_smul,sub_eq_zero] at he
  exact he.symm

theorem Invariant.recurrence (h : Invariant L X Y Z r) (n : ℕ) :
    ((n:ℝ)+3) * L (Z^(n+2)) = ((n:ℝ)+1) * r^2 * L (Z^n) := by
  have ht := h.infinitesimal (n+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at ht
  have he := congrArg (fun f : C(D,ℝ) => L (f * Z^n)) h.sphere
  simp only [add_mul,map_add,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,
    ← pow_add, show 2+n = n+2 by omega, ← h.quarter n] at he
  linear_combination 2*ht + ((n:ℝ)+1)*he

theorem Invariant.moment (h : Invariant L X Y Z r) (n : ℕ) :
    L (Z^n) = unifMoment r n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.unit,unifMoment]
  | one => simpa [unifMoment] using h.infinitesimal 0
  | more n ih _ =>
    have he := h.recurrence n
    rw [ih] at he
    rw [unifMoment] at he ⊢
    have hp : Even (n+2) ↔ Even n := by simp only [Nat.even_iff]; omega
    simp only [hp,Nat.cast_add,Nat.cast_ofNat]
    split <;> rename_i hh
    · rw [ite_eq_left hh] at he
      apply (mul_left_cancel₀ (by positivity : (n:ℝ)+3 ≠ 0))
      rw [he,show (n:ℝ)+2+1 = n+3 by ring,mul_div_cancel₀ _ (by positivity : (n:ℝ)+3 ≠ 0)]
      field_simp
      ring
    rw [ite_eq_right hh,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by positivity)

end Angular
end Hubbard

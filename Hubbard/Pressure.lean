module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

@[expose] public section
noncomputable section
open NormedSpace

namespace Hubbard
namespace Pressure
variable {A : Type*} [CStarAlgebra A]

local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

theorem cancel_pos (H : A) : exp H * exp (-H) = 1 := by
  rw [← exp_add_of_commute (Commute.refl H).neg_right,add_neg_cancel,exp_zero]

theorem cancel_neg (H : A) : exp (-H) * exp H = 1 := by
  simpa only [neg_neg] using cancel_pos (-H)

variable [PartialOrder A] [StarOrderedRing A]

/-- A symmetric exponential estimate implies an order bound without
a commutation hypothesis between the two self-adjoint operators. -/
theorem log_bound {H B : A} (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B)
    {w : ℝ} (h : ‖exp (-H)*exp B*exp (-H)‖ ≤ Real.exp w) :
    B ≤ algebraMap ℝ A w + (H+H) := by
  have hu : IsSelfAdjoint (exp H) := .of_nonneg hH.exp_nonneg
  have hv : IsSelfAdjoint (exp (-H)) := .of_nonneg hH.neg.exp_nonneg
  have he : 0 ≤ exp (-H)*exp B*exp (-H) := by
    have he' := star_left_conjugate_nonneg hB.exp_nonneg (exp (-H))
    rwa [hv] at he'
  have hx := (CStarAlgebra.norm_le_iff_le_algebraMap _ (Real.exp_pos w).le he).mp h
  have ht := star_left_conjugate_le_conjugate hx (exp H)
  rw [hu,← mul_assoc,← mul_assoc,cancel_pos,one_mul,mul_assoc,cancel_neg,mul_one,
    Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,
    ← exp_add_of_commute (Commute.refl H)] at ht
  have ha := CFC.log_le_log ht (IsStrictlyPositive.iff_of_unital.mpr
    ⟨hB.exp_nonneg,isUnit_exp B⟩)
  have ha' : IsStrictlyPositive (exp (H+H)) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨(hH.add hH).exp_nonneg,isUnit_exp _⟩
  rwa [CFC.log_exp _ hB,CFC.log_smul' _ (Real.exp_pos w) ha',Real.log_exp,
    CFC.log_exp _ (hH.add hH)] at ha

omit [PartialOrder A] [StarOrderedRing A] in
theorem unpack (H B : A) :
    exp (-(H+H)) * exp (exp H * B * exp (-H)) = exp (-H)*exp B*exp (-H) := by
  let y : Aˣ := ⟨exp H,exp (-H),cancel_pos H,cancel_neg H⟩
  have he : exp (exp H * B * exp (-H)) = exp H * exp B * exp (-H) :=
    exp_units_conj y B
  rw [he,neg_add,exp_add_of_commute (Commute.refl (-H))]
  simp only [← mul_assoc]
  rw [mul_assoc _ (exp (-H)) (exp H),cancel_neg,mul_one]

theorem order {H B : A} (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B)
    {w : ℝ} (h : ‖exp (-(H+H))*exp (exp H * B * exp (-H))‖ ≤ Real.exp w) :
    B ≤ algebraMap ℝ A w + (H+H) := by
  rw [unpack] at h
  exact log_bound hH hB h

end Pressure
end Hubbard

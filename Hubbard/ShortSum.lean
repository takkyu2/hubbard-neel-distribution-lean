module

public import Hubbard.GapFrame

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}
variable {Z : Finset X}
open Support
variable {r e t u : ℝ}
variable {H Q : Operator X}
variable {p q w : Stamp} {L R : Sheet I X}
variable {C : ℝ} {z : I → ℂ}
local notation "Γ" => globalSign X
variable {U V : I × Face → Operator X} {x : ℂ} {N : ℝ}
    {ℓ : Operator X →L[ℝ] ℝ}
namespace Exterior
variable {D : Exterior Λ H Y I}
open Set
variable {l m : ℝ → Sheet I X} {A₀ A₁ : Operator X}
    {g : ℝ → Operator X} {s : ℝ}
variable {T : ℝ} {W : Operator X →L[ℝ] ℝ}

/-- Real combinations of short exchange currents with contractive masks,
including limits in norm. The index b tracks total coefficient variation. -/
inductive ShortSum (Λ : Lattice X) (Y : Finset X) (d : ℕ) : Operator X → ℝ → Prop
  | word {n : ℕ} {i j : X} {U V : Operator X} {x : ℂ} (hx : ‖x‖ ≤ 1)
      (hw : Current.Walk Λ (↑Y) i j n) (hn : n ≤ d)
      (hu : Charge.Mask.Product Y U) (hv : Charge.Mask.Product Y V) :
      ShortSum Λ Y d (part x (U * Current.twist (spinOrder X) i j * V)) 1
  | zero : ShortSum Λ Y d 0 0
  | add {A B : Operator X} {a b : ℝ}
      (h : ShortSum Λ Y d A a) (g : ShortSum Λ Y d B b) : ShortSum Λ Y d (A+B) (a+b)
  | scale {A : Operator X} {a : ℝ} (h : ShortSum Λ Y d A a) (r : ℝ) :
      ShortSum Λ Y d (r • A) (|r| * a)
  | raise {A : Operator X} {a b : ℝ} (h : ShortSum Λ Y d A a) (hab : a ≤ b) : ShortSum Λ Y d A b
  | limit {A : Operator X} {a : ℝ} {F : ℕ → Operator X} {c : ℕ → ℝ}
      (h : ∀ n, ShortSum Λ Y d (F n) (c n)) (ht : Tendsto F atTop (𝓝 A))
      (hc : Tendsto c atTop (𝓝 a)) : ShortSum Λ Y d A a

theorem ShortSum.nonneg (h : ShortSum Λ Y d A a) : 0 ≤ a := by
  induction h with
  | word => exact zero_le_one
  | zero => exact le_rfl
  | add _ _ ih ig => exact add_nonneg ih ig
  | scale _ r ih => exact mul_nonneg (abs_nonneg r) ih
  | raise _ hab ih => exact ih.trans hab
  | limit _ _ hc ih => exact ge_of_tendsto' hc ih

theorem ShortSum.bound {v : ℝ} (h : ShortSum Λ Y d A a)
    (hf : 0 ≤ v) (hw : ∀ {n : ℕ} {i j : X} {U V : Operator X} {x : ℂ}, ‖x‖ ≤ 1 →
      Current.Walk Λ (↑Y) i j n → n ≤ d → Charge.Mask.Product Y U →
      Charge.Mask.Product Y V → ‖W (part x (U * Current.twist (spinOrder X) i j * V))‖ ≤ v) :
    ‖W A‖ ≤ a * v := by
  induction h with
  | word hx h hn hu hv => rw [one_mul];exact hw hx h hn hu hv
  | zero => simp
  | add _ _ ih ig =>
    rw [map_add,add_mul];exact (norm_add_le ..).trans (add_le_add ih ig)
  | scale _ r ih =>
    rw [map_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | raise _ hab ih => exact ih.trans (mul_le_mul_of_nonneg_right hab hf)
  | limit _ ht hc ih =>
    exact le_of_tendsto_of_tendsto' ((W.continuous.tendsto _).comp ht).norm (hc.mul_const v) ih

end Exterior

end Branch
end Record
end Hubbard.Electron

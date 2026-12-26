module

public import Hubbard.Permitted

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

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def average (z : I → ℂ) : (I → B) →L[ℂ] B := ∑ i, z i • ContinuousLinearMap.proj i

theorem average_apply (z : I → ℂ) (F : I → B) :
    average z F = ∑ i, z i • F i := by
  simp [average,sum_apply]

theorem average_expand (z : I → ℂ) (x : ℂ) (s : ℝ) (F : I × Face → B) :
    average (enlarge s x z) F = average z (fun i => F (i,none)) +
      (Complex.I * (s:ℂ)/2) •
      (x • average z (fun i => F (i,some true)) +
        conj x • average z (fun i => F (i,some false))) := by
  simp only [average_apply,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_bool,
    enlarge,factor,face,Finset.smul_sum,smul_add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  module

/-- A single real functional can spend the gap at the base point. -/
theorem two_sided (ℓ : B →L[ℝ] ℝ) (hl : ∀ y, ℓ y ≤ ‖y‖)
    {s C : ℝ} (hs : 0 < s) {A D : B}
    (hp : ‖A + s • D‖ ≤ C) (hm : ‖A + (-s) • D‖ ≤ C) :
    ‖ℓ D‖ ≤ (C-ℓ A)/s := by
  have hh := (hl _).trans hp
  have hh' := (hl _).trans hm
  simp only [map_add,map_smul,smul_eq_mul] at hh hh'
  rw [Real.norm_eq_abs,le_div_iff₀ hs,mul_comm,← abs_of_pos hs,← abs_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem enlarged_direction (z : I → ℂ) (x : ℂ) (F : I × Face → B)
    (ℓ : B →L[ℝ] ℝ) (hl : ∀ y, ℓ y ≤ ‖y‖) {s C : ℝ} (hs : 0 < s)
    (h : ∀ r : ℝ, r^2 = s^2 → ‖average (enlarge r x z) F‖ ≤ C*(1+s^2/2)) :
    ‖ℓ ((Complex.I/2) • (x • average z (fun i => F (i,some true)) +
      conj x • average z (fun i => F (i,some false))))‖ ≤
      (C*(1+s^2/2)-ℓ (average z (fun i => F (i,none)))) / s := by
  have he (r : ℝ) (hr : r^2 = s^2) := h r hr
  simp only [average_expand,show ∀ r : ℝ, Complex.I*(r:ℂ)/2 = (r:ℂ)*(Complex.I/2)
    by intro; ring,mul_smul,Complex.coe_smul] at he
  exact two_sided ℓ hl hs (he _ rfl) (he _ (neg_sq s))

end Branch
end Record
end Hubbard.Electron

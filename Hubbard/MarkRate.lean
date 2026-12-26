module

public import Hubbard.OppositePhase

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


namespace Mask

variable {f g : X → Table}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Operator X →L[ℝ] E}
variable {h θ s t η : ℝ} {z : ℂ}

variable {v : X → ℝ}



def fieldRate (h θ t : ℝ) (a : Bool) : ℂ :=
  ((h:ℂ) - (orientedAngle θ a:ℂ)*Complex.I) / t

theorem rate_allowed (ht : 0 < t) (hb : h^2+θ^2 ≤ h*t) (a : Bool) :
    ‖1-2*fieldRate h θ t a‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  have hs : (orientedAngle θ a)^2 = θ^2 := by cases a <;> simp [orientedAngle]
  simp [fieldRate,Complex.div_ofReal_re,Complex.div_ofReal_im]
  field_simp
  nlinarith only [hs,hb]

def attenuation (S : Finset X) := ((S.card:ℝ)+1)⁻¹

def duration (S : Finset X) := ((S.card:ℝ)+1) * (1+Real.pi^2)

omit [Fintype X] in
theorem attenuation_pos (S : Finset X) : 0 < attenuation S := by
  unfold attenuation;positivity

omit [Fintype X] in
theorem duration_pos (S : Finset X) : 0 < duration S := by
  unfold duration;positivity

omit [Fintype X] in
theorem attenuation_le (S : Finset X) : attenuation S ≤ 1 := by
  unfold attenuation
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))

omit [Fintype X] in
theorem mark_allowed (S : Finset X) (hθ : |θ| ≤ Real.pi) (a : Bool) :
    ‖1-2*fieldRate (attenuation S) θ (duration S) a‖ ≤ 1 := by
  refine rate_allowed (duration_pos _) ?_ _
  have h : attenuation S * duration S = 1+Real.pi^2 := by
    rw [attenuation,duration,inv_mul_cancel_left₀ (by positivity)]
  rw [h]
  exact add_le_add (pow_le_one₀ (attenuation_pos _).le (attenuation_le _))
    (sq_le_sq.mpr (hθ.trans (le_abs_self _)))

omit [Fintype X] in
theorem attenuation_loss (S : Finset X) :
    1 ≤ Real.exp 1 * (Real.exp (-attenuation S))^S.card := by
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.one_le_exp_iff, mul_neg,← sub_eq_add_neg,
    sub_nonneg,attenuation,mul_inv_le_iff₀ (by positivity),one_mul]
  linarith



theorem phase_rate (h θ s t : ℝ) (a : Bool) :
    Complex.exp (-(s:ℂ) * fieldRate h θ t a) =
      (Real.exp (-(s/t*h)):ℂ) * rotor (orientedAngle (s/t*θ) a) := by
  rw [Complex.ofReal_exp,rotor,← Complex.exp_add,fieldRate]
  congr 1
  cases a <;> simp only [orientedAngle,ite_true,Bool.false_eq_true,ite_false] <;>
    push_cast <;> ring


end Mask

end Charge
end Hubbard.Electron

module

public import Hubbard.MixedField
public import Hubbard.FieldDynamics

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {A B C E : Channel M} {H K : Operator M}

open NormedSpace
variable {p q t : ℝ} {R S V : Operator M} {o}

theorem exp_scalar (x : ℝ) :
    exp (x • (1 : Operator M)) = Real.exp x • (1 : Operator M) := by
  let +nondep : NormedAlgebra ℚ (Operator M) := .restrictScalars ℚ ℝ _
  have he := map_exp (algebraMap ℝ (Operator M))
    (by rw [Algebra.algebraMap_eq_smul_one']; fun_prop) x
  simpa only [Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ] using he.symm

theorem scalar_shift (H : Operator M) (p t : ℝ) :
    Flow.U H t = Real.exp (t*p) • Flow.U (H-p • 1) t := by
  let +nondep : NormedAlgebra ℚ (Operator M) := .restrictScalars ℚ ℝ _
  have hc : Commute (p • (1 : Operator M)) (H-p • 1) :=
    (Commute.one_left _).smul_left _
  have he : Flow.U (p • 1 + (H-p • 1)) t =
      Real.exp (t*p) • Flow.U (H-p • 1) t := by
    rw [Flow.U,smul_add,exp_add_of_commute ((hc.smul_left t).smul_right t),smul_smul,
      exp_scalar,smul_mul_assoc,one_mul]
    rfl
  rwa [add_sub_cancel] at he

def LoRate (H : Operator M) (p : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → Real.exp (t*p) ≤ c * ‖Flow.U H t‖

def HiRate (H : Operator M) (p : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ‖Flow.U H t‖ ≤ c * Real.exp (t*p)

theorem low_eigen {ψ : Ket M} (hψ : mass ψ = 1) (h : H *ᵥ ψ = (p:ℂ) • ψ) :
    LoRate H p := by
  refine ⟨1,one_pos,fun t _ => ?_⟩
  have hs : (H-p • 1) *ᵥ ψ = 0 := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,h,Complex.coe_smul,sub_self]
  have hb := Bound.vec_mul (Flow.U (H-p • 1) t) ψ
  rw [Flow.fixes hs,Bound.vec_unit hψ,mul_one] at hb
  rw [scalar_shift H p t,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
  exact le_mul_of_one_le_right (Real.exp_pos _).le hb

theorem high_skew (hp : (p • 1 - H).PosSemidef) (hk : Kᴴ = -K) :
    HiRate (H+K) p := by
  refine ⟨1,one_pos,fun t ht => ?_⟩
  have hb : ‖Charge.heat (p • 1 - H + -K) t‖ ≤ 1 :=
    Charge.heat_add_bound hp (fun s _ => by
      rw [Charge.heat,neg_neg]
      exact (Bound.gate (Flow.gate hk s)).le) ht.le
  rw [Charge.heat,show -(p • 1 - H + -K) = H+K-p • 1 by abel] at hb
  rw [scalar_shift _ p t,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,one_mul]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hb

theorem high_bound (hp : (p • 1 - H).PosSemidef) : HiRate H p := by
  simpa only [add_zero] using high_skew hp (K := 0) (by simp)

theorem compare_U (hs : R*H = K*R) (h : S*R = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, ‖Flow.U H t‖ ≤ c * ‖Flow.U K t‖ := by
  let +nondep : NormedAlgebra ℚ (Operator M) := .restrictScalars ℚ ℝ _
  refine ⟨‖S‖*‖R‖+1,by positivity,fun t => ?_⟩
  have hx : SemiconjBy R (t • H) (t • K) := by
    rw [SemiconjBy,Matrix.smul_mul,Matrix.mul_smul,hs]
  have he : R * Flow.U H t = Flow.U K t * R := hx.exp_right
  calc
    _ = ‖S*(Flow.U K t*R)‖ := by rw [← he,← mul_assoc,h,one_mul]
    _ ≤ ‖S‖*(‖Flow.U K t‖*‖R‖) := Bound.mul le_rfl (norm_mul_le _ _)
    _ ≤ _ := by linarith [norm_nonneg (Flow.U K t)]

theorem HiRate.transfer (hk : HiRate K p) (hs : R*H = K*R) (h : S*R = 1) :
    HiRate H p := by
  obtain ⟨a,ha,hu⟩ := compare_U hs h
  obtain ⟨b,hb,hv⟩ := hk
  exact ⟨a*b,mul_pos ha hb,fun t ht => by
    rw [mul_assoc]
    exact (hu _).trans (mul_le_mul_of_nonneg_left (hv t ht) ha.le)⟩

theorem LoRate.transfer (hh : LoRate H p) (hs : R*H = K*R) (h : S*R = 1) :
    LoRate K p := by
  obtain ⟨a,ha,hu⟩ := compare_U hs h
  obtain ⟨b,hb,hv⟩ := hh
  exact ⟨b*a,mul_pos hb ha,fun t ht => by
    rw [mul_assoc]
    exact (hv t ht).trans (mul_le_mul_of_nonneg_left (hu t) hb.le)⟩

end Transverse
end Hubbard

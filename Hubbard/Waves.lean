module

public import Hubbard.Ensemble
public import Hubbard.Separated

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

namespace Signal
open Flip
variable {S : Type} [CommGroup S] {I : Type} [Fintype I]
  {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

def wave (B : Type) [NormedRing B] [NormedAlgebra ℂ B] (a : ℂ) (k : S) :=
  (a*Complex.I) • shift B k + (conj a*Complex.I) • shift B k⁻¹

theorem wave_apply (a : ℂ) (k : S) (f : S → B) (s : S) :
    wave B a k f s = (a*Complex.I) • f (k*s) + (conj a*Complex.I) • f (k⁻¹*s) := rfl

theorem wave_regular (a : ℂ) (k : S) : regular (wave B a k) := by
  intro f x
  funext s
  simp only [wave_apply,add_mul,smul_mul_assoc]

theorem wave_commute (a b : ℂ) (k l : S) : Commute (wave B a k) (wave B b l) := by
  unfold wave
  apply Commute.add_left <;> apply Commute.add_right <;>
    exact ((shifts _ _).smul_left _).smul_right _

theorem Tone.inv (χ : Tone S) (k : S) : χ.val k⁻¹ = conj (χ.val k) := by
  have hc : χ.val k ≠ 0 := norm_ne_zero_iff.mp (by rw [χ.unit]; norm_num)
  apply mul_left_cancel₀ hc
  rw [← map_mul,mul_inv_cancel,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    χ.unit,one_pow,Complex.ofReal_one]

theorem wave_real (a : ℂ) (k : S) : RealPhase (wave B a k) := by
  intro χ
  refine ⟨2*(a * χ.val k).re,fun v => ?_⟩
  funext s
  rw [wave_apply,Pi.smul_apply]
  simp only [vector,map_mul,χ.inv,smul_smul,← add_smul]
  congr 1
  have h := Complex.add_conj (a*χ.val k)
  rw [map_mul] at h
  rw [← h]
  ring

theorem wave_leaves {A : S → B} (a : ℂ) (k : S) (h : ∀ s, A (k*s) = A s) :
    leaves (wave B a k) A := by
  have hi (s) : A (k⁻¹*s) = A s := by simpa using (h (k⁻¹*s)).symm
  intro g
  funext s
  simp only [wave_apply,Pi.mul_apply,h,hi,mul_add,mul_smul_comm]

theorem wave_rate {v : S → ℝ} (a : ℂ) (k : S)
    (h : ∀ s, v (k*s) ≤ v s+1) (g : ∀ s, v (k⁻¹*s) ≤ v s+1) :
    Rate v (wave B a k) (2*‖a‖*Real.exp 1) := by
  intro f K hk hf s
  rw [wave_apply]
  apply (norm_add_le ..).trans
  have hh (l : S) (hl : v (l*s) ≤ v s+1) :
      ‖f (l*s)‖ ≤ K*(Real.exp (v s)*Real.exp 1) := by
    rw [← Real.exp_add]
    exact (hf _).trans (by gcongr)
  rw [norm_smul,norm_smul,norm_mul,norm_mul,Complex.norm_I,mul_one,mul_one,RCLike.norm_conj]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hh _ (h s)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hh _ (g s)) (norm_nonneg _))).trans_eq (by ring)


def signal (B : Type) [NormedRing B] [NormedAlgebra ℂ B] (a : I → ℂ) (k : I → S) :=
  ∑ i, wave B (a i) (k i)

theorem signal_apply (a : I → ℂ) (k : I → S) (f : S → B) (s : S) :
    signal B a k f s =
      ∑ i, (((a i)*Complex.I) • f (k i*s) + (conj (a i)*Complex.I) • f ((k i)⁻¹*s)) := by
  simp only [signal,sum_apply,Finset.sum_apply,wave_apply]

theorem signal_real (a : I → ℂ) (k : I → S) : RealPhase (signal B a k) :=
  RealPhase.sum (fun _ => wave_real _ _)

theorem signal_regular (a : I → ℂ) (k : I → S) : regular (signal B a k) :=
  regular.sum _ _ (fun _ _ => wave_regular _ _)

theorem signal_commute {J : Type} [Fintype J] (a : I → ℂ) (k : I → S) (b : J → ℂ) (l : J → S) :
    Commute (signal B a k) (signal B b l) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => wave_commute ..

theorem signal_leaves {A : S → B} (a : I → ℂ) (k : I → S)
    (h : ∀ i s, A (k i*s) = A s) :
    leaves (signal B a k) A :=
  leaves.sum _ (fun i _ => wave_leaves _ _ (h i))

theorem signal_rate {v : S → ℝ} (a : I → ℂ) (k : I → S)
    (h : ∀ i s, v (k i*s) ≤ v s+1) (g : ∀ i s, v ((k i)⁻¹*s) ≤ v s+1) :
    Rate v (signal B a k) (2*(∑ i, ‖a i‖)*Real.exp 1) := by
  intro f K hk hf s
  rw [signal,sum_apply,Finset.sum_apply]
  apply (norm_sum_le ..).trans
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => wave_rate (a i) (k i) (h i) (g i) hk hf s

end Signal
end Record
end Hubbard.Electron

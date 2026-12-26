module

public import Hubbard.BlockPhase

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Hubbard.Reflection
open Matrix
variable {ι : Type} [Fintype ι] {J : Type} [Fintype J] {a : ℝ}



theorem cross_phase (X Y T S : Mat ι) (z : ℂ) (hz : ‖z‖ = 1) :
    2 * (z * (Xᴴ * (T * Y * Sᴴ)).trace).re ≤
      (leftMod X * (T * leftMod Y * Tᴴ)).trace.re +
      (rightMod X * (S * rightMod Y * Sᴴ)).trace.re := by
  have h := block_bound X Y (z • T) S
  have he : star z * z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,
      one_pow,Complex.ofReal_one]
  simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,one_smul,
    trace_smul,smul_eq_mul] at h
  exact h

theorem cross_abs (X Y T S : Mat ι) :
    2 * ‖(Xᴴ * (T * Y * Sᴴ)).trace‖ ≤
      (leftMod X * (T * leftMod Y * Tᴴ)).trace.re +
      (rightMod X * (S * rightMod Y * Sᴴ)).trace.re := by
  obtain ⟨z,hz,he⟩ := align_phase (Xᴴ * (T * Y * Sᴴ)).trace
  rw [← he]
  exact cross_phase X Y T S z hz

variable {T S : J → Mat ι}

theorem polarized_sum (h : Through (transfer T (fun _ => 1)) a)
    (F : Mat ι → Mat ι) (ha : ∀ x, (F x).PosSemidef) (he : ∀ x, hsSq (F x) = hsSq x)
    (X Y : Mat ι) :
    2 * ∑ j, (F X * (T j * F Y * (T j)ᴴ)).trace.re ≤ a * (hsSq X + hsSq Y) := by
  have hh := (mul_le_mul_of_nonneg_left
    (Complex.re_le_norm ((F X)ᴴ * transfer T (fun _ => 1) (F Y)).trace)
      (by norm_num : (0:ℝ) ≤ 2)).trans (h (F X) (F Y))
  rwa [he,he,transfer_real,(ha X).isHermitian.eq] at hh

theorem cross_variation (ht : Through (transfer T (fun _ => 1)) a)
    (hs : Through (transfer S (fun _ => 1)) a) (X Y : Mat ι) :
    2 * ∑ j, ‖(Xᴴ * (T j * Y * (S j)ᴴ)).trace‖ ≤ a * (hsSq X + hsSq Y) := by
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cross_abs X Y (T j) (S j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hb
  linarith only [polarized_sum ht leftMod left_psd left_hs X Y,
    polarized_sum hs rightMod right_psd right_hs X Y,hb]


end Hubbard.Reflection

module

public import Hubbard.Reflection

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Hubbard.Reflection
variable {ι : Type} [Fintype ι]


open Matrix

def leftMod (W : Mat ι) : Mat ι := CFC.abs Wᴴ
def rightMod (W : Mat ι) : Mat ι := CFC.abs W
def diagonalPair (A B : Mat ι) := fromBlocks A (0 : Mat ι) 0 B
def corner (W : Mat ι) := fromBlocks (leftMod W) W Wᴴ (rightMod W)

theorem left_psd (W : Mat ι) : (leftMod W).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)

theorem right_psd (W : Mat ι) : (rightMod W).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg _)

theorem left_sq (W : Mat ι) : leftMod W * leftMod W = W * Wᴴ := by
  rw [leftMod,CFC.abs_mul_abs,star_eq_conjTranspose,conjTranspose_conjTranspose]

theorem right_sq (W : Mat ι) : rightMod W * rightMod W = Wᴴ * W :=
  CFC.abs_mul_abs _

theorem diagonalPair_psd {A B : Mat ι} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (diagonalPair A B).PosSemidef := by
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨D,hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  simpa only [diagonalPair,hc,hd,star_eq_conjTranspose,fromBlocks_conjTranspose,
    fromBlocks_multiply,conjTranspose_zero,mul_zero,zero_mul,add_zero,zero_add]
    using posSemidef_conjTranspose_mul_self (diagonalPair C D)

theorem corner_psd (W : Mat ι) : (corner W).PosSemidef := by
  let Y := fromBlocks (0 : Mat ι) W Wᴴ (0 : Mat ι)
  have hy : IsSelfAdjoint Y := by simp [IsSelfAdjoint,Y,star_eq_conjTranspose,fromBlocks_conjTranspose]
  have he : CFC.abs Y = diagonalPair (leftMod W) (rightMod W) := by
    unfold CFC.abs
    rw [CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg Y)
      (diagonalPair_psd (left_psd W) (right_psd W)).nonneg,hy]
    simp only [diagonalPair,Y,fromBlocks_multiply,left_sq,right_sq,zero_mul,mul_zero,zero_add,add_zero]
  have hh : 0 ≤ CFC.abs Y + Y := by
    rw [CFC.abs_add_self Y hy,two_smul]
    exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)
  rw [he] at hh
  simpa only [corner,diagonalPair,Y,fromBlocks_add,add_zero,zero_add] using hh.posSemidef

theorem trace_blocks (A B C D : Mat ι) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  rw [trace,Fintype.sum_sum_type]
  rfl

/-- Cauchy inequality for a single path, retaining the phase factor.
The two diagonal terms will be summed with positive coefficients. -/
theorem block_bound (X Y T S : Mat ι) :
    2 * (Xᴴ * (T * Y * Sᴴ)).trace.re ≤
      (leftMod X * (T * leftMod Y * Tᴴ)).trace.re +
      (rightMod X * (S * rightMod Y * Sᴴ)).trace.re := by
  have h := trace_nonneg (corner_psd X)
    ((corner_psd Y).mul_mul_conjTranspose_same (diagonalPair T (-S)))
  have he : (X * (S * Yᴴ * Tᴴ)).trace.re = (Xᴴ * (T * Y * Sᴴ)).trace.re := by
    have hh := Matrix.trace_conjTranspose (Xᴴ * (T * Y * Sᴴ))
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at hh
    rw [Matrix.trace_mul_comm] at hh
    rw [mul_assoc S,hh,Complex.star_def,Complex.conj_re]
  simp only [corner,diagonalPair,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,
    conjTranspose_neg,zero_mul,mul_zero,zero_add,add_zero,mul_neg,neg_mul,neg_neg,
    trace_blocks,trace_add,trace_neg,Complex.add_re,Complex.neg_re] at h
  linarith only [h,he]


theorem block_phase (X Y T : Mat ι) (z : ℂ) (hz : ‖z‖ = 1) :
    2 * (z * (Xᴴ * (T * Y * Tᴴ)).trace).re ≤
      (leftMod X * (T * leftMod Y * Tᴴ)).trace.re +
      (rightMod X * (T * rightMod Y * Tᴴ)).trace.re := by
  have h := block_bound X Y (z • T) T
  have he : star z * z = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  simp only [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,one_smul,
    trace_smul,smul_eq_mul] at h
  exact h

theorem align_phase (a : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*a).re = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨1,by simp,by simp [ha]⟩
  refine ⟨(‖a‖:ℂ)/a,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr ha)]
  rw [div_mul_cancel₀ _ ha,Complex.ofReal_re]

theorem block_norm (X Y T : Mat ι) :
    2 * ‖(Xᴴ * (T * Y * Tᴴ)).trace‖ ≤
      (leftMod X * (T * leftMod Y * Tᴴ)).trace.re +
      (rightMod X * (T * rightMod Y * Tᴴ)).trace.re := by
  obtain ⟨z,hz,he⟩ := align_phase (Xᴴ * (T * Y * Tᴴ)).trace
  rw [← he]
  exact block_phase X Y T z hz

def hsSq (X : Mat ι) : ℝ := (Xᴴ * X).trace.re

theorem left_hs (X : Mat ι) : hsSq (leftMod X) = hsSq X := by
  rw [hsSq,(left_psd _).isHermitian.eq,left_sq,trace_mul_comm]
  rfl

theorem right_hs (X : Mat ι) : hsSq (rightMod X) = hsSq X := by
  rw [hsSq,(right_psd _).isHermitian.eq,right_sq]
  rfl


/-- Pathwise transfer with a complex multiplier on each record. The
positive scalar weight of a record is absorbed into the Kraus matrix. -/
def transfer {J : Type} [Fintype J] (T : J → Mat ι) (w : J → ℂ) (Y : Mat ι) : Mat ι :=
  ∑ j, w j • (T j * Y * (T j)ᴴ)

def Through (P : Mat ι → Mat ι) (c : ℝ) : Prop :=
  ∀ X Y, 2 * ‖(Xᴴ * P Y).trace‖ ≤ c * (hsSq X + hsSq Y)

variable {J : Type} [Fintype J] (T : J → Mat ι)

theorem transfer_matrix (w : J → ℂ) (X Y : Mat ι) :
    (Xᴴ * transfer T w Y).trace = ∑ j, w j * (Xᴴ * (T j * Y * (T j)ᴴ)).trace := by
  simp only [transfer,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]

theorem transfer_real (X Y : Mat ι) :
    (Xᴴ * transfer T (fun _ => 1) Y).trace.re =
      ∑ j, (Xᴴ * (T j * Y * (T j)ᴴ)).trace.re := by
  simp only [transfer_matrix,one_mul,Complex.re_sum]

theorem total_variation {c : ℝ} (h : Through (transfer T (fun _ => 1)) c) (X Y : Mat ι) :
    2 * ∑ j, ‖(Xᴴ * (T j * Y * (T j)ᴴ)).trace‖ ≤ c * (hsSq X + hsSq Y) := by
  have hp (F : Mat ι → Mat ι) (ha : ∀ x, (F x).PosSemidef) (he : ∀ x, hsSq (F x) = hsSq x) :
      2 * ∑ j, (F X * (T j * F Y * (T j)ᴴ)).trace.re ≤ c * (hsSq X + hsSq Y) := by
    have hh := (mul_le_mul_of_nonneg_left
      (Complex.re_le_norm ((F X)ᴴ * transfer T (fun _ => 1) (F Y)).trace)
        (by norm_num : (0:ℝ) ≤ 2)).trans (h (F X) (F Y))
    rwa [he,he,transfer_real,(ha X).isHermitian.eq] at hh
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => block_norm X Y (T j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hb
  linarith only [hp leftMod left_psd left_hs,hp rightMod right_psd right_hs,hb]

theorem transfer_phase {c : ℝ} (h : Through (transfer T (fun _ => 1)) c)
    {w : J → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) : Through (transfer T w) c := by
  intro X Y
  rw [transfer_matrix]
  apply le_trans _ (total_variation T h X Y)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw j)

end Hubbard.Reflection

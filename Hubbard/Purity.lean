module

public import XXZ.Checkerboard

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

namespace Patch
variable {X : Type} [Fintype X] {m n : Table X}

/-- Density matrix of a local table in the occupation basis. -/
def D (m : Table X) : Op X := fun i j => m (matrixWord j i)

def purity (m : Table X) : ℝ := ∑ i : Config X, ∑ j : Config X, ‖m (matrixWord i j)‖ ^ 2

theorem moment_trace (m : Table X) (A : Op X) :
    moment m A = (A * D m).trace := rfl

theorem trace_unit (A : Op X) (i j : Config X) :
    (wordOp (matrixWord i j) * A).trace = A j i := by
  have he : wordOp (matrixWord i j) = Matrix.single i j 1 := by
    ext k l : 1
    simp [unit_entry, Matrix.single_apply,eq_comm]
  rw [he,Matrix.trace_single_mul,one_smul]

theorem purity_trace (m : Table X) : purity m = ((D m)ᴴ * D m).trace.re := by
  simp only [purity,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Complex.star_def,D,Complex.re_sum,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,neg_mul,sub_neg_eq_add,Complex.sq_norm,Complex.normSq_apply]

theorem spin_D {a b : ℝ} (hm : Rep m) {U : Op X} (hu : IsGate U)
    (hv : ∀ x c, act U (ladder x c) = changed x c a b) :
    D (spin a b m) = U * D m * Uᴴ := by
  ext i j : 1
  change spin a b m (matrixWord j i) = _
  rw [spin_eval _ _ hm hu hv,moment_trace,act,Matrix.mul_assoc _ U (D m),
    Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U,trace_unit]

theorem spin_purity (hm : Rep m) {a b : ℝ} (hs : a^2+b^2=1) :
    purity (spin a b m) = purity m := by
  obtain ⟨U,hu,hv,_⟩ := turns X hs
  rw [purity_trace,purity_trace,spin_D hm hu hv]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have he (B : Op X) : Uᴴ * (U * B) = B := by rw [← mul_assoc,hu,one_mul]
  simp only [mul_assoc,he]
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc,show Uᴴ * U = 1 from hu,mul_one]

theorem phase_purity (m : Table X) {z : ℂ} (hz : ‖z‖ = 1) :
    purity (rotate (fun _ => z) m) = purity m := by
  simp only [purity,rotate,phase_constant hz,norm_mul,norm_zpow,hz,one_zpow,one_mul]

theorem continuous_purity : Continuous (purity (X := X)) := by
  unfold purity
  fun_prop


theorem minimum_unique {r : Table X} (hm : Rep m) (hn : Rep n)
    (he : purity n = purity m) (hr : Mid r m n)
    (hle : purity m ≤ purity r) : m = n := by
  have hs (w : Word X) : ‖m w - n w‖^2 =
      2 * ‖m w‖^2 + 2 * ‖n w‖^2 - 4 * ‖r w‖^2 := by
    rw [hr w,norm_div]
    norm_num [Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,div_pow]
    ring
  let g (i j : Config X) := ‖m (matrixWord i j) - n (matrixWord i j)‖^2
  have hi : ∑ i, ∑ j, g i j = 2 * purity m + 2 * purity n - 4 * purity r := by
    simp only [g,hs,purity,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  have hg (i j) : 0 ≤ g i j := sq_nonneg _
  have hz : ∑ i, ∑ j, g i j = 0 := le_antisymm (by linarith)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hg i j)
  have hmn (i j : Config X) : m (matrixWord i j) = n (matrixWord i j) := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => hg i j)).mp hz i (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hg i j).mp h1 j (Finset.mem_univ _)
    simpa [g,sub_eq_zero] using h2
  funext w
  rw [← hm.word,← hn.word]
  simp only [moment,hmn]

end Patch
end Hubbard

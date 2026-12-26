module

public import Hubbard.FreeMove

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

theorem add_particle (q : M → ℂ) (σ : Config M) (x : M) (hx : σ x = false) :
    wavePhase q (Function.update σ x true) = q x * wavePhase q σ := by
  rw [wavePhase,wavePhase,← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ (fun i => if σ i then q i else 1) (Finset.mem_univ x)]
  have hh : (∏ i ∈ Finset.univ.erase x, if Function.update σ x true i then q i else 1) =
      ∏ i ∈ Finset.univ.erase x, if σ i then q i else 1 :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp [hh,hx]

theorem down_D (i : M) (q : M → ℂ) :
    c o i false * D q = q i • (D q * c o i false) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,D_action,D_action]
  funext σ
  rw [c_action,Pi.smul_apply,phased,phased,c_action]
  by_cases h : σ i = false
  · simp only [h,ite_true,Bool.not_false,add_particle q σ i h,smul_eq_mul]
    ring
  simp [h]

theorem ann_D (z : ℂ) (q : M → ℂ) :
    Rel o (D fun _ => z) q (z • q) := by
  simp only [Rel,annihilate,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,down_D,Pi.smul_apply,smul_eq_mul,mul_smul,smul_comm (q _) z]

theorem pairing_diag (q : M → ℂ) (z : ℂ) :
    pairing q (z • q) = z * (∑ i, Complex.normSq (q i) : ℝ) := by
  rw [pairing,dotProduct_smul,smul_eq_mul,dotProduct,Complex.ofReal_sum]
  simp only [Pi.star_apply,Complex.star_def,mul_comm (conj _),Complex.mul_conj]

theorem upper_D (hz : 0 < z.im) : Upper o (D fun _ => z) := by
  refine ⟨by simp [headVal,D,vac,wavePhase],fun q => ⟨_,ann_D o z q,fun hn => ?_⟩⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  rw [pairing_diag,Complex.im_mul_ofReal]
  exact mul_pos hz (Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩)

def seed (M : Type) [Fintype M] (t : ℝ) : Op M := D fun _ => 1 + t*Complex.I

@[simp] theorem seed_zero : seed M 0 = 1 := by
  have h : wavePhase (fun _ : M => 1) = 1 := by ext σ; simp [wavePhase]
  simp [seed,D,h]

theorem upper_seed {t : ℝ} (ht : 0 < t) : Upper o (seed M t) :=
  upper_D o (by simpa)

theorem seed_continuous : Continuous (seed M) := by
  apply continuous_matrix
  intro r s
  simp only [seed,D,Matrix.diagonal_apply,wavePhase]
  split
  · apply continuous_finsetProd
    intro i _
    split <;> fun_prop
  exact continuous_const

end Transverse
end Hubbard

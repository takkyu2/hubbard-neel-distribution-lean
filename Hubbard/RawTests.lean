module

public import Hubbard.Pulses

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

namespace Test
open Current
variable {m n : ℕ}

/-- Within each time interval each schedule flips at most one bit. -/
def Sparse (F : Test X m) : Prop :=
  ∀ i l, F.mask i l = 1 ∨ ∃ p, F.mask i l = negative p

omit [Fintype X] in
theorem Sparse.shift {F : Test X m} (h : F.Sparse) (he : m = n) :
    (F.shift he).Sparse := by subst n; exact h

omit [Fintype X] in
theorem Sparse.diff {F H : Test X m} (h : F.Sparse) (g : H.Sparse) : (F.diff H).Sparse := by
  intro j
  exact Sum.rec h g j

omit [Fintype X] in
theorem Sparse.scale {F : Test X m} (h : F.Sparse) (x : ℝ) : (F.scale x).Sparse := h

omit [Fintype X] in
theorem Sparse.follow {F : Test X m} {H : Test X n} (h : F.Sparse) (g : H.Sparse) :
    (F.follow H).Sparse := by
  intro i l
  induction l using Fin.addCases with
  | left j =>
    simp only [Test.follow,Fin.append_left]
    exact h i.1 j
  | right j =>
    simp only [Test.follow,Fin.append_right]
    exact g i.2 j

omit [Fintype X] in
theorem sparse_probe (p : Slot X) (u τ : ℝ) : (probe p u τ).Sparse := by
  have hn (p : Slot X) : (short (negative p)).Sparse :=
    fun _ _ => Or.inr ⟨p,rfl⟩
  have he : (echo p.1 u τ).Sparse := ((hn _).diff (hn _)).scale _
  have hg : (short (1 : Mask X)).Sparse := fun _ _ => Or.inl rfl
  unfold probe
  split
  · exact ((he.follow hg).diff (hg.follow he)).scale _
  exact he.follow hg

omit [Fintype X] in
theorem sparse_sequence (w : List (Slot X)) (u τ : ℝ) : (sequence u τ w).Sparse := by
  induction w with
  | nil => exact fun _ _ => Or.inl rfl
  | cons p w ih =>
    rw [sequence]
    exact ((sparse_probe p u τ).follow ih).shift _

variable (G : Lattice X) (t u e : ℝ) {τ : ℝ}

theorem raw_echo (hτ : τ ≠ 0) (i : X) :
    (echo i u 1).output G t u e τ = (τ:ℂ) • (echo i u τ).output G t u e τ := by
  rw [echo,echo,out_scale,out_scale,smul_smul]
  simp [hτ]

theorem raw_probe (hτ : τ ≠ 0) (p : Slot X) :
    (probe p u 1).output G t u e τ =
      ((τ:ℂ)^(1 + if p.2 then 1 else 0)) • (probe p u τ).output G t u e τ := by
  by_cases hp : p.2 = true
  · simp only [probe,hp,↓reduceIte,out_scale,out_diff,out_follow,
      raw_echo G t u e hτ,smul_mul_assoc,mul_smul_comm,← smul_sub,smul_smul,
      inv_one,Complex.ofReal_one,one_mul,Complex.ofReal_inv,
      pow_succ,pow_zero,mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hτ),mul_one]
  simp only [probe,hp,Bool.false_eq_true,↓reduceIte,out_follow,raw_echo G t u e hτ,smul_mul_assoc,add_zero,pow_one]

theorem raw_sequence (hτ : τ ≠ 0) (w : List (Slot X)) :
    (sequence u 1 w).output G t u e τ =
      ((τ:ℂ)^(w.length + speed w)) • (sequence u τ w).output G t u e τ := by
  induction w with
  | nil => simp [speed,sequence]
  | cons p w ih =>
    simp only [sequence,out_shift,out_follow,raw_probe G t u e hτ,ih,
      smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,List.length_cons]
    simp only [speed,List.map_cons,List.sum_cons]
    congr 2
    omega

/-- The test is independent of time. Its first nonzero coefficient
can be read without differentiating any of the experimental data. -/
theorem raw (hu : 0 < u) {P : Operator X} {Ω : Set X} {N k : ℕ} {b : ℝ}
    (h : Cost (generators G t u e) Ω P N k b) :
    ∃ (F : Test X (2*N)) (g : ℝ → Operator X), F.Local Ω ∧ F.Sparse ∧
      F.variation ≤ b*(4/u)^N ∧ Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 P) ∧
      ∀ τ : ℝ, τ ≠ 0 → F.output G t u e τ = (τ:ℂ)^(N+k) • g τ := by
  obtain ⟨I,fi,w,a,hw,ha,rfl⟩ := h
  let F (τ : ℝ) (i : I) : Test X (2*N) :=
    (sequence u τ (w i)).shift (congrArg (2*·) (hw i).1)
  refine ⟨blend a (F 1),fun τ => (blend a (F τ)).output G t u e τ,?_,?_,?_,?_,?_⟩
  · intro i
    exact ((local_sequence (hw i.1).2.2 u 1).shift _ i.2)
  · intro i
    exact ((sparse_sequence (w i.1) u 1).shift _ i.2)
  · rw [var_blend]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [F,var_shift,(hw i).1,one_mul,inv_one,one_pow,mul_one] using
      sequence_cost u hu one_pos (w i)
  · simp only [out_blend,F,out_shift]
    exact tendsto_finsetSum _ fun i _ => (sequence_limit G t u e hu (w i)).const_smul _
  intro τ hτ
  simp only [out_blend,F,out_shift,Finset.smul_sum,raw_sequence G t u e hτ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (hw i).1,← (hw i).2.1,smul_comm]

end Test
end Record
end Hubbard.Electron

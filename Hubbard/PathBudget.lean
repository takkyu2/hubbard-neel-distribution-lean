module

public import Hubbard.Coupled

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

/-- Only the aggregate of coefficients on a common history has to contract. -/
def Budget (M : Submonoid (I → ℂ)) (z : I → ℂ) :=
  ∀ v ∈ M, ‖∑ i, z i * v i‖ ≤ 1

/-- Two Kraus families, one common history and one allowed branch vector per path. -/
def Simple (M : Submonoid (I → ℂ)) (F : I → Operator X) (a : ℝ) :=
  ∃ (J : Type) (_ : Fintype J) (T S : J → Op X) (w : J → I → ℂ),
    (∀ j, w j ∈ M) ∧ ‖plain T‖ ≤ a ∧ ‖plain S‖ ≤ a ∧
    ∀ i, F i = coupled T S fun j => w j i

/-- A closed absolutely convex extension of finite path bounds, in dual form. -/
def Safe (M : Submonoid (I → ℂ)) (F : I → Operator X) (a : ℝ) :=
  ∀ (Q : (I → Operator X) →L[ℂ] Operator X) (c : ℝ), 0 ≤ c →
    (∀ D b, Simple M D b → ‖Q D‖ ≤ c * b) → ‖Q F‖ ≤ c * a

omit [Fintype I] in
theorem Simple.nonneg (h : Simple M F a) : 0 ≤ a := by
  obtain ⟨_,_,_,_,_,_,ht,_⟩ := h
  exact (norm_nonneg _).trans ht

omit [Fintype I] in
theorem Simple.safe (h : Simple M F a) : Safe M F a := fun _ _ _ hq => hq _ _ h

omit [Fintype I] in
theorem Simple.mul (h : Simple M F a) (g : Simple M G b) : Simple M (F*G) (a*b) := by
  obtain ⟨J,_,T,S,w,hw,ht,hs,hf⟩ := h
  obtain ⟨H,_,U,V,z,hz,hu,hv,hg⟩ := g
  refine ⟨J × H,inferInstance,chain T U,chain S V,fun j => w j.1 * z j.2,
    fun j => M.mul_mem (hw j.1) (hz j.2),?_,?_,fun i => ?_⟩
  · rw [plain_chain]
    exact (norm_mul_le _ _).trans (mul_le_mul ht hu (norm_nonneg _) ((norm_nonneg _).trans ht))
  · rw [plain_chain]
    exact (norm_mul_le _ _).trans (mul_le_mul hs hv (norm_nonneg _) ((norm_nonneg _).trans hs))
  · rw [Pi.mul_apply,hf,hg,← coupled_chain]
    rfl

theorem Safe.mul (h : Safe M F a) (g : Safe M G b) : Safe M (F*G) (a*b) := by
  intro Q c hc hq
  have hb : 0 ≤ b := by
    have h0 := g 0 1 zero_le_one fun _ _ hh => by simpa using hh.nonneg
    simpa using h0
  rw [mul_comm a b,← mul_assoc]
  refine h (Q.comp ((ContinuousLinearMap.mul ℂ _).flip G)) (c*b) (by positivity) ?_
  intro D d hd
  rw [mul_right_comm]
  refine g (Q.comp (ContinuousLinearMap.mul ℂ _ D)) (c*d) (mul_nonneg hc hd.nonneg) ?_
  intro E e he
  rw [mul_assoc]
  exact hq _ _ (hd.mul he)

theorem Simple.contraction {z : I → ℂ} (h : Simple M F a) (hz : Budget M z) :
    ‖∑ i, z i • F i‖ ≤ a := by
  obtain ⟨J,_,T,S,w,hw,ht,hs,hf⟩ := h
  have he : ∑ i, z i • F i = coupled T S (fun j => ∑ i, z i * w j i) := by
    simp only [hf,coupled,Finset.smul_sum,smul_smul,Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [he]
  exact coupled_bound ht hs (fun j => hz _ (hw j))

theorem Safe.contraction {z : I → ℂ} (h : Safe M F a) (hz : Budget M z) :
    ‖∑ i, z i • F i‖ ≤ a := by
  let Q : (I → Operator X) →L[ℂ] Operator X := ∑ i, z i • ContinuousLinearMap.proj i
  have he (D : I → Operator X) : Q D = ∑ i, z i • D i := by
    simp [Q,sum_apply]
  rw [← he]
  simpa only [one_mul] using h Q 1 zero_le_one (fun D b hd => by
    rw [he,one_mul]
    exact hd.contraction hz)

omit [Fintype I] in
theorem Safe.mono (h : Safe M F a) (hab : a ≤ b) : Safe M F b :=
  fun Q c hc hq => (h Q c hc hq).trans (mul_le_mul_of_nonneg_left hab hc)

omit [Fintype I] in
theorem Safe.add (h : Safe M F a) (g : Safe M G b) : Safe M (F+G) (a+b) := by
  intro Q c hc hq
  rw [map_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h _ _ hc hq) (g _ _ hc hq))

omit [Fintype I] in
theorem Safe.smul (h : Safe M F a) (z : ℂ) : Safe M (z • F) (‖z‖ * a) := by
  intro Q c hc hq
  rw [map_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ _ hc hq) (norm_nonneg _)

omit [Fintype I] in
theorem Safe.limit {H : Type*} {l : Filter H} [NeBot l] {D : H → I → Operator X}
    {d : H → ℝ} (hs : ∀ n, Safe M (D n) (d n)) (hf : Tendsto D l (𝓝 F))
    (ha : Tendsto d l (𝓝 a)) : Safe M F a := by
  intro Q c hc hq
  exact le_of_tendsto_of_tendsto' ((Q.continuous.tendsto _).comp hf).norm
    (ha.const_mul c) fun n => hs n Q c hc hq

omit [Fintype I] in
theorem Simple.pair {T S : Op X} (ht : ‖cp T‖ ≤ a) (hs : ‖cp S‖ ≤ a) :
    Simple M (fun _ => twoLeg T S) a := by
  refine ⟨Unit,inferInstance,fun _ => T,fun _ => S,fun _ => 1,
    fun _ => M.one_mem,?_,?_,fun _ => ?_⟩
  · simpa [plain_eq] using ht
  · simpa [plain_eq] using hs
  · simp [coupled]

omit [Fintype I] in
theorem Simple.one : Simple M (1 : I → Operator X) 1 := by
  have ht : ‖cp (1 : Op X)‖ ≤ 1 := by rw [cp_one,norm_one]
  simpa only [twoLeg_self,cp_one,Pi.one_def] using (Simple.pair (M:=M) ht ht)

omit [Fintype I] in
theorem Simple.pow (h : Simple M F a) (n : ℕ) : Simple M (F^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

end Branch
end Record
end Hubbard.Electron

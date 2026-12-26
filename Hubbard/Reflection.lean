module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Hubbard.Reflection
variable {ι X : Type} [Fintype ι] [Fintype X]

abbrev Mat (ι : Type) := Matrix ι ι ℂ

variable {A B W K : Mat ι} {D : X → Mat ι} {u e : ℝ}

def Within (s : ι → Prop) (A : Mat ι) : Prop := ∀ i j, A i j ≠ 0 → s i ∧ s j

theorem trace_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hC,Matrix.star_eq_conjTranspose,← Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- Splitting a Hermitian vector does not enlarge its support. -/
theorem split_kernel (hA : A.IsHermitian) (hAB : A * B = 0)
    (v : ι → ℂ) (hv : (A - B) *ᵥ v = 0) : A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
  rw [Matrix.sub_mulVec,sub_eq_zero] at hv
  have hh : (Aᴴ * A) *ᵥ v = 0 := by
    rw [hA.eq,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_mulVec,hAB,Matrix.zero_mulVec]
  have hz : A *ᵥ v = 0 := by
    apply dotProduct_star_self_eq_zero.mp
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hh,dotProduct_zero]
  exact ⟨hz,hv.symm.trans hz⟩

theorem in_support {s : ι → Prop} (hA : A.IsHermitian) (hs : Within s W)
    (hk : ∀ v, W *ᵥ v = 0 → A *ᵥ v = 0) : Within s A := by
  have hc (i j) (he : A i j ≠ 0) : s j := by
    by_contra hn
    have hw : W *ᵥ Pi.single j (1:ℂ) = 0 := by
      funext k
      have hz : W k j = 0 := by_contra fun h => hn (hs k j h).2
      simp [Matrix.mulVec_single,hz]
    have hg := congrFun (hk _ hw) i
    simp [Matrix.mulVec_single] at hg
    exact he hg
  intro i j he
  refine ⟨hc j i ?_,hc i j he⟩
  rw [← hA.eq]
  simpa

theorem split_support {s : ι → Prop} (h : W.IsHermitian) (hs : Within s W) :
    ∃ A B : Mat ι, A.PosSemidef ∧ B.PosSemidef ∧
      W = A-B ∧ A*B = 0 ∧ Within s A ∧ Within s B := by
  have ha : (W⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)
  have hb : (W⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _)
  have he : W⁺ - W⁻ = W := CFC.posPart_sub_negPart W h
  have hz : W⁺ * W⁻ = 0 := CFC.posPart_mul_negPart W
  have hk (v) (hv : W *ᵥ v = 0) := split_kernel ha.isHermitian hz v (he.symm ▸ hv)
  exact ⟨_,_,ha,hb,he.symm,hz,in_support ha.isHermitian hs (fun _ hv => (hk _ hv).1),
    in_support hb.isHermitian hs (fun _ hv => (hk _ hv).2)⟩

def residual (K : Mat ι) (D : X → Mat ι) (u e : ℝ) (A : Mat ι) :=
  K*A + A*K - (u:ℂ) • ∑ i, D i * A * D i - (e:ℂ) • A

/-- Rayleigh principle on the specified block. -/
structure Minimum (s : ι → Prop) (K : Mat ι) (D : X → Mat ι) (u e : ℝ) : Prop where
  kinetic : K.IsHermitian
  density : ∀ i, (D i).IsHermitian
  attractive : 0 < u
  bound : ∀ A, Within s A → 0 ≤ (Aᴴ * residual K D u e A).trace.re
  kernel : ∀ A, Within s A → (Aᴴ * residual K D u e A).trace.re = 0 → residual K D u e A = 0

variable {A B W K : Mat ι} {D : X → Mat ι} {u e : ℝ} {s : ι → Prop}

theorem residual_add (K : Mat ι) (D : X → Mat ι) (u e : ℝ) (A B : Mat ι) :
    residual K D u e (A+B) = residual K D u e A + residual K D u e B := by
  simp only [residual,mul_add,add_mul,Finset.sum_add_distrib,smul_add]
  abel

theorem residual_sub (K : Mat ι) (D : X → Mat ι) (u e : ℝ) (A B : Mat ι) :
    residual K D u e (A-B) = residual K D u e A - residual K D u e B := by
  simp only [residual,mul_sub,sub_mul,Finset.sum_sub_distrib,smul_sub]
  abel

theorem residual_smul (K : Mat ι) (D : X → Mat ι) (u e : ℝ) (z : ℂ) (A : Mat ι) :
    residual K D u e (z • A) = z • residual K D u e A := by
  simp only [residual,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,← Finset.smul_sum,smul_comm z]

theorem Minimum.adjoint (h : Minimum s K D u e) (hw : residual K D u e W = 0) :
    residual K D u e Wᴴ = 0 := by
  have he := congrArg Matrix.conjTranspose hw
  simp only [residual,Matrix.conjTranspose_zero,Matrix.conjTranspose_mul,Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,Complex.star_def,
    Complex.conj_ofReal,h.kinetic.eq,fun i => (h.density i).eq,mul_assoc] at he ⊢
  rwa [add_comm (K * _)]

theorem orthogonal {A B : Mat ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hz : A*B = 0) : B*A = 0 := by
  simpa only [Matrix.conjTranspose_mul,ha.eq,hb.eq,Matrix.conjTranspose_zero]
    using congrArg Matrix.conjTranspose hz

theorem Minimum.cross (h : Minimum s K D u e) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (hz : A*B = 0) :
    (Aᴴ * residual K D u e B).trace.re ≤ 0 := by
  have ht : (A * (K*B)).trace = 0 := by
    rw [← mul_assoc,Matrix.trace_mul_cycle,orthogonal ha.isHermitian hb.isHermitian hz,
      zero_mul,Matrix.trace_zero]
  have hp (i) : 0 ≤ (A * (D i * B * D i)).trace.re :=
    trace_nonneg ha (by simpa only [(h.density i).eq] using hb.mul_mul_conjTranspose_same (D i))
  rw [ha.isHermitian.eq,residual,mul_sub,mul_sub,mul_add,← mul_assoc A B,hz,zero_mul,
    add_zero,Matrix.mul_smul,Matrix.mul_smul,hz,smul_zero,sub_zero,Matrix.trace_sub,ht,
    Matrix.trace_smul,Finset.mul_sum,Matrix.trace_sum]
  simp only [smul_eq_mul,Complex.sub_re,Complex.zero_re,Complex.re_ofReal_mul,Complex.re_sum]
  exact sub_nonpos.mpr (mul_nonneg h.attractive.le (Finset.sum_nonneg fun i _ => hp i))

theorem Minimum.part (h : Minimum s K D u e) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hz : A*B = 0) (hs : Within s A) (he : residual K D u e A = residual K D u e B) :
    residual K D u e A = 0 :=
  h.kernel A hs (le_antisymm (by rw [he]; exact h.cross ha hb hz) (h.bound A hs))

theorem Minimum.split (h : Minimum s K D u e) (herm : W.IsHermitian)
    (hs : Within s W) (hw : residual K D u e W = 0) :
    ∃ A B : Mat ι, A.PosSemidef ∧ B.PosSemidef ∧ W = A-B ∧ A*B = 0 ∧
      Within s A ∧ Within s B ∧ residual K D u e A = 0 ∧ residual K D u e B = 0 := by
  obtain ⟨A,B,ha,hb,he,hz,h1,h2⟩ := split_support herm hs
  rw [he,residual_sub,sub_eq_zero] at hw
  exact ⟨A,B,ha,hb,he,hz,h1,h2,h.part ha hb hz h1 hw,
    h.part hb ha (orthogonal ha.isHermitian hb.isHermitian hz) h2 hw.symm⟩

variable {A B W K : Mat ι} {D : X → Mat ι} {u e : ℝ} {s : ι → Prop}

def Preserves (A T : Mat ι) := ∀ v, A *ᵥ v = 0 → A *ᵥ (T *ᵥ v) = 0

/-- Algebraic irreducibility only within the allowed particle block. -/
def Irreducible (s : ι → Prop) (K : Mat ι) (D : X → Mat ι) : Prop :=
  ∀ A : Mat ι, Within s A → A ≠ 0 → Preserves A K → (∀ i, Preserves A (D i)) →
    ∀ v : ι → ℂ, (∀ i, v i ≠ 0 → s i) → A *ᵥ v = 0 → v = 0

theorem Minimum.stable (h : Minimum s K D u e) (ha : A.PosSemidef)
    (he : residual K D u e A = 0) : Preserves A K ∧ ∀ i, Preserves A (D i) := by
  have hv (v : ι → ℂ) (hz : A *ᵥ v = 0) :
      A *ᵥ (K *ᵥ v) = (u:ℂ) • ∑ i, D i *ᵥ (A *ᵥ (D i *ᵥ v)) := by
    have hw := congrArg (fun T : Mat ι => T *ᵥ v) he
    simp only [residual,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sum_mulVec,
      ← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,Matrix.zero_mulVec,smul_zero,zero_add,sub_zero,
      sub_eq_zero] at hw
    exact hw
  have hd (i) : Preserves A (D i) := by
    intro v hz
    have hl : star v ᵥ* A = 0 := by
      have ht := congrArg star hz
      rwa [Matrix.star_mulVec,ha.isHermitian.eq,star_zero] at ht
    let f (j : X) := star (D j *ᵥ v) ⬝ᵥ A *ᵥ (D j *ᵥ v)
    have hf (j : X) : star v ⬝ᵥ D j *ᵥ (A *ᵥ (D j *ᵥ v)) = f j := by
      rw [Matrix.dotProduct_mulVec]
      unfold f
      rw [Matrix.star_mulVec,(h.density j).eq]
    have ht := congrArg (fun x => star v ⬝ᵥ x) (hv v hz)
    change star v ⬝ᵥ A *ᵥ _ = star v ⬝ᵥ _ at ht
    rw [Matrix.dotProduct_mulVec,hl,zero_dotProduct,dotProduct_smul,dotProduct_sum,smul_eq_mul] at ht
    simp_rw [hf] at ht
    have hu : ∑ j, f j = 0 :=
      (mul_eq_zero.mp ht.symm).resolve_left (Complex.ofReal_ne_zero.mpr h.attractive.ne')
    exact ha.dotProduct_mulVec_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha.dotProduct_mulVec_nonneg (D j *ᵥ v))).mp hu i
        (Finset.mem_univ _))
  refine ⟨fun v hz => ?_,hd⟩
  rw [hv v hz]
  simp only [fun i => hd i v hz,Matrix.mulVec_zero,Finset.sum_const_zero,smul_zero]

theorem Minimum.trivial_kernel (h : Minimum s K D u e) (hi : Irreducible s K D)
    (ha : A.PosSemidef) (hs : Within s A) (he : residual K D u e A = 0) (hn : A ≠ 0)
    (v : ι → ℂ) (hv : ∀ i, v i ≠ 0 → s i) (hz : A *ᵥ v = 0) : v = 0 :=
  hi A hs hn (h.stable ha he).1 (h.stable ha he).2 v hv hz

theorem Minimum.diagonal (h : Minimum s K D u e) (hi : Irreducible s K D)
    (ha : A.PosSemidef) (hs : Within s A) (he : residual K D u e A = 0) (hn : A ≠ 0)
    (i : ι) (hi' : s i) : 0 < (A i i).re := by
  let v : ι → ℂ := Pi.single i 1
  have hc : star v ⬝ᵥ A *ᵥ v = A i i := by
    simp [v,Matrix.mulVec_single,dotProduct,Pi.single_apply]
  have hp := ha.dotProduct_mulVec_nonneg v
  rw [hc,Complex.nonneg_iff] at hp
  apply hp.1.lt_of_ne
  intro h0
  have hz := ha.dotProduct_mulVec_zero_iff.mp (hc.trans (Complex.ext h0.symm hp.2.symm))
  have hv (j) (hj : v j ≠ 0) : s j := by
    by_cases hj' : j = i
    · exact hj' ▸ hi'
    exact (hj (Pi.single_eq_of_ne hj' _)).elim
  have hzero := h.trivial_kernel hi ha hs he hn v hv hz
  simpa [v] using congrFun hzero i

theorem Minimum.sign (h : Minimum s K D u e) (hi : Irreducible s K D)
    (hw : W.IsHermitian) (hs : Within s W) (he : residual K D u e W = 0) :
    W.PosSemidef ∨ (-W).PosSemidef := by
  obtain ⟨A,B,ha,hb,rfl,hz,h1,h2,hA,_⟩ := h.split hw hs he
  by_cases hh : A = 0
  · subst A; exact Or.inr (by simpa)
  have hg : B = 0 := by
    ext i j : 1
    have hz' : A *ᵥ B.col j = 0 := by
      funext k
      exact Matrix.ext_iff.mpr hz k j
    exact congrFun (h.trivial_kernel hi ha h1 hA hh _ (fun k hk => (h2 k j hk).1) hz') i
  rw [hg,sub_zero]
  exact Or.inl ha

variable {A B W K : Mat ι} {D : X → Mat ι} {u e : ℝ} {s : ι → Prop}

omit [Fintype ι] in
theorem Within.adj (h : Within s W) : Within s Wᴴ := by
  intro i j hz
  rw [Matrix.conjTranspose_apply] at hz
  exact (h j i (by simpa using hz)).symm

omit [Fintype ι] in
theorem Within.sub (h : Within s A) (k : Within s B) : Within s (A-B) := by
  intro i j hz
  by_cases ha : A i j = 0
  · exact k i j (by simpa [ha] using hz)
  exact h i j ha

omit [Fintype ι] in
theorem Within.add (h : Within s A) (k : Within s B) : Within s (A+B) := by
  intro i j hz
  by_cases ha : A i j = 0
  · exact k i j (by simpa [ha] using hz)
  exact h i j ha

omit [Fintype ι] in
theorem Within.smul (h : Within s A) (z : ℂ) : Within s (z • A) :=
  fun i j he => h i j fun hz => he (by simp [hz])

def test (w : ι → ℝ) (A : Mat ι) := ∑ i, (w i:ℂ) * A i i

theorem test_adj (w : ι → ℝ) (A : Mat ι) : test w Aᴴ = conj (test w A) := by
  simp [test]

theorem test_add (w : ι → ℝ) (A B : Mat ι) : test w (A+B) = test w A + test w B := by
  simp [test,mul_add,Finset.sum_add_distrib]

theorem test_neg (w : ι → ℝ) (A : Mat ι) : test w (-A) = -test w A := by
  simp [test,Finset.sum_neg_distrib]

theorem test_smul (w : ι → ℝ) (z : ℂ) (A : Mat ι) : test w (z • A) = z * test w A := by
  simp only [test,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable {w : ι → ℝ}

theorem Minimum.positive_test (h : Minimum s K D u e) (hi : Irreducible s K D)
    (ha : W.PosSemidef) (hs : Within s W) (he : residual K D u e W = 0)
    (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, s i ∧ 0 < w i) (hn : W ≠ 0) : 0 < (test w W).re := by
  simp only [test,Complex.re_sum,Complex.re_ofReal_mul]
  apply Finset.sum_pos'
  · intro i _
    apply mul_nonneg (hw i)
    by_cases hx : W i i = 0
    · simp [hx]
    exact (h.diagonal hi ha hs he hn _ (hs i i hx).1).le
  obtain ⟨i,hs',hw'⟩ := hp
  exact ⟨i,Finset.mem_univ _,mul_pos hw' (h.diagonal hi ha hs he hn i hs')⟩

theorem Minimum.hermitian_zero (h : Minimum s K D u e) (hi : Irreducible s K D)
    (ha : W.IsHermitian) (hs : Within s W) (he : residual K D u e W = 0)
    (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, s i ∧ 0 < w i) (ht : test w W = 0) : W = 0 := by
  by_contra hn
  rcases h.sign hi ha hs he with hpos|hneg
  · have hf := h.positive_test hi hpos hs he hw hp hn
    simp [ht] at hf
  have hn' : Within s (-W) := by simpa using hs.smul (-1)
  have he' : residual K D u e (-W) = 0 := by
    simpa [he] using residual_smul K D u e (-1) W
  have hf := h.positive_test hi hneg hn' he' hw hp (neg_ne_zero.mpr hn)
  simp [test_neg,ht] at hf

/-- A single nonnegative diagonal test detecting at least one allowed configuration
cannot annihilate a nonzero complex ground matrix. -/
theorem Minimum.zero_of_test (h : Minimum s K D u e) (hi : Irreducible s K D)
    (hs : Within s W) (he : residual K D u e W = 0)
    (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, s i ∧ 0 < w i) (ht : test w W = 0) : W = 0 := by
  have hz (A : Mat ι) (hA : Within s A) (he' : residual K D u e A = 0)
      (ht' : test w A = 0) : A + Aᴴ = 0 := by
    apply h.hermitian_zero hi _ (hA.add hA.adj) _ hw hp
    · rw [test_add,test_adj,ht',map_zero,zero_add]
    · simp [Matrix.IsHermitian,add_comm]
    rw [residual_add,he',h.adjoint he',add_zero]
  have hr := hz W hs he ht
  have hc := hz (Complex.I • W) (hs.smul _)
    (by rw [residual_smul,he,smul_zero]) (by rw [test_smul,ht,mul_zero])
  have had : Wᴴ = -W := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hr)
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,had,neg_smul,smul_neg,
    neg_neg,← add_smul,smul_eq_zero] at hc
  exact hc.resolve_left (by intro hh; have := congrArg Complex.im hh; norm_num at this)

theorem Minimum.unique (h : Minimum s K D u e) (hi : Irreducible s K D)
    (ha : Within s A) (hb : Within s B) (he : residual K D u e A = 0)
    (hf : residual K D u e B = 0) (hn : A ≠ 0) : ∃ z : ℂ, B = z • A := by
  have h0 : ∃ i, s i := by
    by_contra! hx
    apply hn
    ext i j : 1
    exact by_contra fun hg => hx i (ha i j hg).1
  obtain ⟨i,hx⟩ := h0
  let w := fun _ : ι => (1:ℝ)
  have hp : ∃ i, s i ∧ 0 < w i := ⟨i,hx,one_pos⟩
  have hw : ∀ i, 0 ≤ w i := fun _ => zero_le_one
  have hn' : test w A ≠ 0 := fun hh => hn (h.zero_of_test hi ha he hw hp hh)
  let z := test w B / test w A
  refine ⟨z,sub_eq_zero.mp (h.zero_of_test hi (hb.sub (ha.smul z)) ?_ hw hp ?_)⟩
  · rw [residual_sub,hf,residual_smul,he,smul_zero,sub_zero]
  rw [sub_eq_add_neg,test_add,test_neg,test_smul,div_mul_cancel₀ _ hn',add_neg_cancel]

end Hubbard.Reflection

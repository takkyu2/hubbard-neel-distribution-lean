module

public import XY.Symmetry

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix

namespace Hubbard.Fermion

variable {M : Type} [Fintype M]

/-- An arbitrary Jordan–Wigner ordering of the modes. -/
abbrev Order (M : Type) := M ↪ ℕ

def order (M : Type) [Fintype M] : Order M :=
  (Fintype.equivFin M).toEmbedding.trans Fin.valEmbedding

def Signs (q : M → ℂ) := ∀ i, q i * q i = 1

variable {q : M → ℂ} (o : Order M)

omit [Fintype M] in
theorem Signs.cases (h : Signs q) (i : M) : q i = 1 ∨ q i = -1 :=
  mul_self_eq_one_iff.mp (h i)

omit [Fintype M] in
theorem Signs.norm (h : Signs q) (i : M) : ‖q i‖ = 1 := by
  rcases h.cases i with he|he <;> simp [he]

omit [Fintype M] in
theorem Signs.real (h : Signs q) (i : M) : conj (q i) = q i := by
  rcases h.cases i with he|he <;> simp [he]

theorem Signs.wave (h : Signs q) : Signs (wavePhase q) := by
  intro σ
  unfold wavePhase
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by cases σ i <;> simp [h i]

def D (q : M → ℂ) : Op M := Matrix.diagonal (wavePhase q)

theorem D_action (q : M → ℂ) (ψ : Wave M) : D q *ᵥ ψ = phased q ψ := by
  funext σ
  simp [D,Matrix.mulVec,dotProduct,Matrix.diagonal_apply,phased]

theorem D_comm (q r : M → ℂ) : D q * D r = D r * D q := by
  simp only [D,Matrix.diagonal_mul_diagonal,mul_comm]

theorem Signs.D_adj (h : Signs q) : (D q)ᴴ = D q := by
  ext i j : 1
  rw [Matrix.conjTranspose_apply,Complex.star_def]
  by_cases he : i = j
  · subst j; simpa only [D,Matrix.diagonal_apply_eq] using h.wave.real i
  simp [D, he, Ne.symm he]

theorem Signs.D_sq (h : Signs q) : D q * D q = 1 := by
  simp only [D,Matrix.diagonal_mul_diagonal,h.wave _,Matrix.diagonal_one]

theorem Signs.gate (h : Signs q) : IsGate (D q) := by rw [IsGate,h.D_adj,h.D_sq]

theorem Signs.letter (h : Signs q) (i : M) (b : Bool) :
    ladder i b * D q = q i • (D q * ladder i b) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,D_action,D_action]
  funext σ
  simpa [wordPhase,h.real,phased] using phase_action q h.norm ψ [(i,b)] σ

def before (i j : M) : ℂ := if o j < o i then -1 else 1

omit [Fintype M] in
theorem before_sign (i : M) : Signs (before o i) := by
  intro j
  unfold before
  split <;> norm_num

omit [Fintype M] in
theorem before_self (i : M) : before o i i = 1 := by simp [before]

omit [Fintype M] in
theorem before_flip {i j : M} (h : i ≠ j) : before o i j = -before o j i := by
  rcases lt_or_gt_of_ne (o.injective.ne h) with he|he <;> simp [before,he,not_lt.mpr he.le]

/-- Creation (true) and annihilation (false) on the full occupation Fock space. -/
def c (i : M) (b : Bool) : Op M := D (before o i) * ladder i b

theorem c_action (i : M) (b : Bool) (ψ : Wave M) (σ : Config M) :
    (c o i b *ᵥ ψ) σ = if σ i = b then wavePhase (before o i) σ *
      ψ (Function.update σ i (!b)) else 0 := by
  rw [c,← Matrix.mulVec_mulVec,D_action,phased,ladder_apply]
  split <;> simp

theorem c_adj (i : M) (b : Bool) : (c o i b)ᴴ = c o i (!b) := by
  rw [c,c,Matrix.conjTranspose_mul,ladder_adj,(before_sign o i).D_adj,
    (before_sign o i).letter,before_self,one_smul]

theorem c_mul (i j : M) (a b : Bool) :
    c o i a * c o j b =
      before o j i • ((D (before o i) * D (before o j)) * (ladder i a * ladder j b)) := by
  rw [c,c,← mul_assoc, mul_assoc (D _) (ladder _ _),(before_sign o j).letter,
    Matrix.mul_smul,Matrix.smul_mul]
  simp only [mul_assoc]

theorem c_same (i : M) (a b : Bool) : c o i a * c o i b = ladder i a * ladder i b := by
  rw [c_mul,before_self,(before_sign o i).D_sq,one_smul,one_mul]

theorem c_swap {i j : M} (h : i ≠ j) (a b : Bool) :
    c o i a * c o j b = -(c o j b * c o i a) := by
  rw [c_mul,c_mul,ladder_commute h,D_comm,before_flip o h,neg_smul,neg_neg]

theorem c_nil (i : M) (b : Bool) : c o i b * c o i b = 0 := by
  rw [c_same]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,ladder_apply,ladder_apply]
  cases b <;> simp

theorem car (i j : M) (a b : Bool) :
    c o i a * c o j b + c o j b * c o i a = if i = j ∧ a ≠ b then 1 else 0 := by
  by_cases he : i = j
  · subst j
    by_cases h : a = b
    · subst b; simp [c_nil]
    rw [c_same,c_same]
    cases a <;> cases b <;> simp_all [add_comm,← show ∀ x : M, hop x x = ladder x true * ladder x false
      from fun _ => rfl] <;> simpa only [add_comm] using anti_commute i
  rw [c_swap o he]
  simp [he]

end Hubbard.Fermion

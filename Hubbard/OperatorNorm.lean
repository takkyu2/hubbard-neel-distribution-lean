module

public import Hubbard.Decode

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace Hubbard
open Electron Fermion

variable {M : Type} [Fintype M]

namespace Bound

def vector (ψ : Wave M) : EuclideanSpace ℂ (Config M) := WithLp.toLp 2 ψ

theorem vec_mass (ψ : Wave M) : ‖vector ψ‖^2 = mass ψ := EuclideanSpace.norm_sq_eq _

theorem vec_mul (A : Op M) (ψ : Wave M) :
    ‖vector (A *ᵥ ψ)‖ ≤ ‖A‖ * ‖vector ψ‖ :=
  Matrix.l2_opNorm_mulVec A (vector ψ)

theorem vec_unit {ψ : Wave M} (h : mass ψ = 1) : ‖vector ψ‖ = 1 := by
  nlinarith [vec_mass ψ,norm_nonneg (vector ψ)]

theorem product (ψ : Wave M) (A B : Op M) :
    ‖ev ψ (A * B)‖ ≤ ‖vector (Aᴴ *ᵥ ψ)‖ * ‖vector (B *ᵥ ψ)‖ := by
  have he : ev ψ (A*B) = inner ℂ (vector (Aᴴ *ᵥ ψ)) (vector (B *ᵥ ψ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    change star ψ ⬝ᵥ (A*B) *ᵥ ψ = star (Aᴴ *ᵥ ψ) ⬝ᵥ B *ᵥ ψ
    rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  rw [he]
  exact norm_inner_le_norm _ _

theorem expectation (ψ : Wave M) (A : Op M) : ‖ev ψ A‖ ≤ ‖A‖ * mass ψ := by
  have h := product ψ 1 A
  rw [one_mul,Matrix.conjTranspose_one,Matrix.one_mulVec] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (vec_mul A ψ) (norm_nonneg _)).trans_eq
    (by rw [← vec_mass]; ring))

theorem unit {ψ : Wave M} (hn : mass ψ = 1) (A : Op M) : ‖ev ψ A‖ ≤ ‖A‖ :=
  (expectation ψ A).trans_eq (by rw [hn,mul_one])

theorem gate {U : Op M} (h : IsGate U) : ‖U‖ = 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [show Uᴴ * U = 1 from h,norm_one] at he
  nlinarith [norm_nonneg U]

theorem proj {P : Op M} (ha : Pᴴ = P) (hp : P*P=P) : ‖P‖ ≤ 1 := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [ha,hp] at he
  nlinarith [norm_nonneg P]

theorem mul {A B : Op M} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b := (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem add {A B : Op M} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A+B‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add ha hb)

theorem sub {A B : Op M} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A-B‖ ≤ a+b := (norm_sub_le _ _).trans (add_le_add ha hb)

theorem comm {A B : Op M} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖bracket A B‖ ≤ 2*a*b := (sub (mul ha hb) (mul hb ha)).trans_eq (by ring)

theorem diag {d : Config M → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ σ, ‖d σ‖ ≤ r) :
    ‖(Matrix.diagonal d : Op M)‖ ≤ r := by
  rw [Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hr).mpr h

theorem fermion (o : Fermion.Order M) (i : M) (s : Bool) : ‖c o i s‖ ≤ 1 := by
  have ht : ‖c o i false‖ ≤ 1 := by
    have he := Matrix.l2_opNorm_conjTranspose_mul_self (c o i false)
    rw [c_adj,c_same] at he
    have hh := proj (Control.pj_adj i) (Control.pj_sq i)
    change ‖ladder i true * ladder i false‖ ≤ 1 at hh
    change ‖ladder i true * ladder i false‖ = _ at he
    rw [he] at hh
    nlinarith
  cases s
  · exact ht
  simpa only [c_adj,Bool.not_false] using (Matrix.l2_opNorm_conjTranspose (c o i false)).trans_le ht

end Bound
end Hubbard

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace Hubbard
open Electron Fermion

variable {M : Type} [Fintype M]


namespace Bound

theorem sum {I : Type} (s : Finset I) (A : I → Op M) {r : ℝ}
    (h : ∀ i ∈ s, ‖A i‖ ≤ r) : ‖∑ i ∈ s, A i‖ ≤ s.card * r :=
  (norm_sum_le s A).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul ..))

variable {X : Type} [Fintype X] (o : Ordering X)

theorem bil (i : X) (s : Bool) (j : X) (t : Bool) : ‖bilinear o i s j t‖ ≤ 1 :=
  (mul (fermion o (i,s) true) (fermion o (j,t) false)).trans_eq (one_mul _)

theorem link_le (i j : X) (s : Bool) : ‖link o i j s‖ ≤ 2 :=
  (add (bil o i s j s) (bil o j s i s)).trans_eq (by norm_num)

theorem both (i j : X) : ‖∑ s, link o i j s‖ ≤ 4 := by
  rw [Fintype.sum_bool]
  exact (add (link_le o i j true) (link_le o i j false)).trans_eq (by norm_num)

theorem hop (G : Electron.Lattice X) : ‖hopping G o‖ ≤ 8 * (Fintype.card X:ℝ) := by
  rw [hopping,mul_comm,← Finset.card_univ]
  apply sum
  intro i _
  rw [Fintype.sum_bool]
  exact (add (both o _ _) (both o _ _)).trans_eq (by norm_num)

end Bound
end Hubbard

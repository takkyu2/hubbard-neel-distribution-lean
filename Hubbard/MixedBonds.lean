module

public import Hubbard.Exchange
public import Hubbard.Taylor

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator InnerProductSpace
namespace Hubbard
open Electron Fermion

variable {M : Type} [Fintype M]


namespace Bound

variable {ψ : Wave M} {A P : Op M} {a p : ℝ}

theorem on_unit (hn : mass ψ = 1) (ha : ‖A‖ ≤ a) : ‖vector (A *ᵥ ψ)‖ ≤ a :=
  (vec_mul A ψ).trans (by rw [vec_unit hn,mul_one]; exact ha)

theorem left (hn : mass ψ = 1) (ha : ‖A‖ ≤ a) (hp : Pᴴ = P) (he : ‖vector (P *ᵥ ψ)‖ ≤ p) :
    ‖ev ψ (P*A)‖ ≤ p*a := by
  have h := product ψ P A
  rw [hp] at h
  exact h.trans (mul_le_mul he (on_unit hn ha) (norm_nonneg _) ((norm_nonneg _).trans he))

theorem right (hn : mass ψ = 1) (ha : ‖A‖ ≤ a) (he : ‖vector (P *ᵥ ψ)‖ ≤ p) :
    ‖ev ψ (A*P)‖ ≤ a*p := by
  have h := product ψ A P
  have hb := on_unit hn ((Matrix.l2_opNorm_conjTranspose A).trans_le ha)
  exact h.trans (mul_le_mul hb he (norm_nonneg _) ((norm_nonneg _).trans hb))

theorem project_gap (hn : mass ψ = 1) (ha : ‖A‖ ≤ a)
    (hp : Pᴴ = P) (hs : P*P=P) (he : ‖vector ((1-P) *ᵥ ψ)‖ ≤ p) :
    ‖ev ψ (P*A*P) - ev ψ A‖ ≤ 2*a*p := by
  have hi : P*A*P - A = -(1-P)*A - P*A*(1-P) := by noncomm_ring
  have hP := proj hp hs
  have hb := (mul hP ha).trans_eq (one_mul _)
  rw [← ev_sub,hi,neg_mul,ev_sub,Electron.Flow.ev_negative]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact (add_le_add (left hn ha (by simp [hp]) he) (right hn hb he)).trans_eq (by ring)

end Bound
end Hubbard

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable {ψ : Ket X} {p : ℝ}

def Sparse (ψ : Ket X) (p : ℝ) : Prop :=
  ∀ i, ‖Bound.vector (bad i *ᵥ ψ)‖ ≤ p

theorem Single.sparse (hs : Single ψ) : Sparse ψ 0 := by
  intro i
  rw [hs i]
  change ‖(0 : EuclideanSpace ℂ _)‖ ≤ 0
  simp

theorem Sparse.miss (hs : Sparse ψ p) (i j : X) :
    ‖Bound.vector ((1 - active i j) *ᵥ ψ)‖ ≤ 2*p := by
  have hp := (norm_nonneg _).trans (hs i)
  have hi := pow_le_pow_left₀ (norm_nonneg _) (hs i) 2
  have hj := pow_le_pow_left₀ (norm_nonneg _) (hs j) 2
  rw [Bound.vec_mass,mass_proj ψ (bad_adj _) (bad_sq _)] at hi hj
  have hb := (Exchange.miss ψ i j).trans (add_le_add hi hj)
  rw [← Bound.vec_mass] at hb
  nlinarith only [hb,hp,sq_nonneg p]

theorem Sparse.back (hs : Sparse ψ p) (hn : mass ψ = 1) {i j : X} (h : i ≠ j) :
    ‖ev ψ (make o i j * (make o i j)ᴴ)‖ ≤ 16*p := by
  have h1 := (Bound.mul (make_norm o i j) (adj_norm o i j)).trans_eq (by norm_num : (4:ℝ)*4=16)
  have h2 := Bound.left hn h1 (bad_adj i) (hs i)
  rw [← mul_assoc,born_pair o h,mul_comm p] at h2
  exact h2

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable {ψ : Ket X} {p : ℝ}

theorem diagonal_comm (i j : X) :
    bracket (excite o i j) (gen o i j) =
      ((make o i j)ᴴ * make o i j - make o i j * (make o i j)ᴴ) +
      ((make o i j)ᴴ * make o i j - make o i j * (make o i j)ᴴ) := by
  unfold bracket excite gen
  noncomm_ring

theorem Sparse.diagonal (G : Lattice X) (hs : Sparse ψ p) (hn : mass ψ = 1)
    {i j : X} (h : i ≠ j) :
    |(ev ψ (bracket (excite o i j) (gen o i j))).re -
      4 * (ev ψ (effective o G i j)).re| ≤ 128*p := by
  have hh := Bound.project_gap hn
    (Bound.add (norm_effective o G i j) (norm_effective o G i j))
    (active_adj i j) (active_sq i j) (hs.miss i j)
  have hb := (Complex.abs_re_le_norm _).trans hh
  rw [← make_sq o G h,ev_add,Complex.sub_re,Complex.add_re] at hb
  have hc := (Complex.abs_re_le_norm _).trans (hs.back o hn h)
  rw [diagonal_comm,ev_add,ev_sub,Complex.add_re,Complex.sub_re]
  rw [abs_le] at hb hc ⊢
  constructor <;> linarith only [hb,hc]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

variable {ψ : Ket X} {p : ℝ}

def Flips (i : X) (R : Operator X) : Prop := bad i * R + R * bad i = R

variable {i j k l : X} {R S : Operator X}

theorem Flips.sub (hr : Flips i R) (hs : Flips i S) : Flips i (R-S) := by
  unfold Flips at *
  rw [mul_sub,sub_mul,sub_add_sub_comm,hr,hs]

theorem Flips.bracket (hr : Flips i R) (hs : Commute (bad i) S) :
    Flips i (bracket R S) := by
  apply Flips.sub
  · unfold Flips at *
    rw [← mul_assoc,mul_assoc R S,← hs.eq,← mul_assoc,← add_mul,hr]
  unfold Flips at *
  rw [← mul_assoc,hs.eq,mul_assoc,mul_assoc S R,← mul_add,hr]

theorem Flips.small (h : Flips i R) (hs : Sparse ψ p) (hn : mass ψ = 1) (hr : ‖R‖ ≤ 128) :
    |(ev ψ R).re| ≤ 256*p := by
  have hl := Bound.left hn hr (bad_adj i) (hs i)
  have hr' := Bound.right hn hr (hs i)
  apply (Complex.abs_re_le_norm _).trans
  conv_lhs => rw [← show bad i * R + R * bad i = R from h,ev_add]
  exact (norm_add_le _ _).trans ((add_le_add hl hr').trans_eq (by ring))

theorem excite_flip (h : i ≠ j) : Flips i (excite o i j) := by
  have ha : bad i * (make o i j)ᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul,bad_adj,Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose (empty_pair o i j)
  have hb : (make o i j)ᴴ * bad i = (make o i j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,bad_adj] using
      congrArg Matrix.conjTranspose (born_pair o h)
  rw [Flips,excite,mul_add,add_mul,ha,hb,born_pair o h,empty_pair,zero_add,add_zero]

theorem excite_swap (i j : X) : excite o i j = excite o j i := by
  rw [excite,make_swap,excite]

theorem Sparse.off (hs : Sparse ψ p) (hn : mass ψ = 1) (h : i ≠ j)
    (hd : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l)) :
    |(ev ψ (bracket (excite o i j) (gen o k l))).re| ≤ 256*p := by
  have hb : ‖bracket (excite o i j) (gen o k l)‖ ≤ 128 :=
    (Bound.comm (excite_norm o i j) (gen_norm o k l)).trans_eq (by norm_num)
  rcases hd with ha|ha
  · exact ((excite_flip o h).bracket (gen_built o k l _ (bad_comm ..) (bad_comm ..)
      (away o ha.1 ha.2))).small hs hn hb
  have he : Flips j (excite o i j) := by rw [excite_swap]; exact excite_flip o h.symm
  exact (he.bracket (gen_built o k l _ (bad_comm ..) (bad_comm ..)
    (away o ha.1 ha.2))).small hs hn hb

end Exchange
end Hubbard.Electron

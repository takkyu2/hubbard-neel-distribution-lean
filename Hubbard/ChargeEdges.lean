module

public import Hubbard.OddCharge

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)


variable {i j : X}

theorem create_level (h : i ≠ j) : Level (make o i j) 2 := by
  simp only [Level,count,sum_bracket,count_make o h,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Int.cast_ofNat,two_smul]

theorem link_level (h : i ≠ j) :
    bracket (count X) (Exchange.transfer o i j) = (2:ℂ) • gen o i j := by
  let B := Exchange.transfer o i j
  have he (k : X) : bracket (bad k) B =
      (if i=k then B*good i - B*bad i else 0) + (if j=k then B*good j - B*bad j else 0) := by
    by_cases hi : i=k
    · subst k;simp [B,h.symm,bracket,flip o h]
    by_cases hj : j=k
    · subst k;simp only [hi,ite_false,ite_true,zero_add,B,bracket,transfer_swap o i j,flip o h.symm]
    simp [B,hi,hj,bracket,(away o (Ne.symm hi) (Ne.symm hj)).eq]
  have he' : (make o i j)ᴴ = B*bad i*bad j := by
    have hc (x : X) (hx : bad x * B = B * good x) : good x * B = B * bad x := by
      rw [good,sub_mul,one_mul,hx,good,mul_sub,mul_one,sub_sub_cancel]
    rw [make_adj,active,mul_assoc]
    change good i*(good j*B) = _
    rw [hc j (by dsimp [B];rw [transfer_swap,flip o h.symm]),← mul_assoc,hc i (flip o h)]
  change bracket _ B = _
  simp only [count,sum_bracket,he,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,gen,he',two_smul]
  unfold make active good B
  noncomm_ring

theorem rest_level (h : i ≠ j) : Level (rest o i j) 0 := by
  have h₁ := create_level o h
  have h₂ := h₁.adjoint
  rw [Level,rest,bracket_sub,link_level o h,excite,bracket_add,h₁,h₂,gen]
  push_cast
  module

inductive Piece
  | up | down | flat
  deriving DecidableEq

instance : Fintype Piece where
  elems := {.up,.down,.flat}
  complete e := by cases e <;> simp

def height : Piece → ℤ
  | .up => 2
  | .down => -2
  | .flat => 0

def edge (i j : X) : Piece → Operator X
  | .up => make o i j
  | .down => (make o i j)ᴴ
  | .flat => rest o i j

theorem edge_level (h : i ≠ j) (e : Piece) : Level (edge o i j e) (height e) := by
  cases e
  · exact create_level o h
  · exact (create_level o h).adjoint
  · exact rest_level o h

theorem edge_norm (i j : X) (e : Piece) : ‖edge o i j e‖ ≤ 12 := by
  cases e
  · exact (make_norm o i j).trans (by norm_num)
  · exact (adj_norm o i j).trans (by norm_num)
  · exact (norm_sub_le _ _).trans
      ((add_le_add (transfer_norm o i j) (excite_norm o i j)).trans (by norm_num))

theorem edge_built (i j : X) (e : Piece) : Built o i j (edge o i j e) := by
  cases e
  · exact make_built o i j
  · exact adj_built o i j
  · exact fun T a b c => c.sub_right (excite_built o i j T a b c)

theorem edge_sum (i j : X) : ∑ e, edge o i j e = Exchange.transfer o i j := by
  have hu : (Finset.univ : Finset Piece) = {.up,.down,.flat} := by
    ext e;cases e <;> simp
  rw [hu]
  simp [edge,rest,excite]
  abel

theorem even_height (z : Piece) : Even (height z) := by
  cases z <;> norm_num [height]

theorem shifted_gap {A : Operator X} {k : ℤ} (h : i ≠ j) (e : Piece)
    (hA : Level A k) (hk : Odd k) :
    Level (bracket (edge o i j e) A) (height e + k) ∧ Odd (height e + k) :=
  (edge_level o h e).step hA (even_height e) hk

end Charge
end Hubbard.Electron

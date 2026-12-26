module

public import Hubbard.Singlet
public import Hubbard.ParticleHole

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable (G : Lattice X) (o : Ordering X)

def down (i : Mode X) : Bool := !i.2
def eta (i : Mode X) : ℂ := if i.2 then 1 else G.sign i.1

omit [Fintype X] in
theorem signs : Signs (eta G) := by
  rintro ⟨i,s⟩
  cases s <;> simp [eta,← Complex.ofReal_mul,G.unit]

omit [Fintype X] in
theorem Lattice.ne (i : X) (a : Bool) : i ≠ G.next i a := by
  intro h
  have he := G.opposite i a
  rw [← h] at he
  nlinarith [G.unit i]

def shiba : Operator X := W o down (eta G)

theorem shiba_gate : IsGate (shiba G o) := W_gate _ _ (signs G)

theorem shiba_up (i : X) (b : Bool) :
    act (shiba G o) (c o (i,true) b) = c o (i,true) b := by
  rw [shiba,W_c _ _ (signs G)]
  simp [eta,Fermion.bit,down]

theorem shiba_dn (i : X) (b : Bool) :
    act (shiba G o) (c o (i,false) b) = (G.sign i:ℂ) • c o (i,false) (!b) := by
  rw [shiba,W_c _ _ (signs G)]
  rfl

theorem shiba_n_up (i : X) : act (shiba G o) (n o i true) = n o i true := by
  simp only [n,bilinear,create,destroy,(shiba_gate G o).act_mul,shiba_up]

theorem shiba_n_dn (i : X) : act (shiba G o) (n o i false) = 1 - n o i false := by
  rw [n,bilinear,create,destroy,(shiba_gate G o).act_mul,shiba_dn,shiba_dn,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,G.unit,Complex.ofReal_one,one_smul]
  apply eq_sub_of_add_eq
  exact (car o (i,false) (i,false) false true).trans (by simp)

theorem shiba_double : act (shiba G o) (doublons o) = N o true - doublons o := by
  simp only [doublons,act_sum,(shiba_gate G o).act_mul,shiba_n_up,shiba_n_dn,mul_sub,mul_one,
    Finset.sum_sub_distrib,N]

theorem shiba_bond_dn {i j : X} (h : i ≠ j) (hs : G.sign i * G.sign j = -1) :
    act (shiba G o) (bilinear o i false j false) = bilinear o j false i false := by
  have hs' : G.sign j * G.sign i = -1 := (mul_comm _ _).trans hs
  simp only [bilinear,create,destroy,(shiba_gate G o).act_mul,shiba_dn,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,hs',Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_smul,Bool.not_true,Bool.not_false]
  rw [c_swap o (show (i,false) ≠ (j,false) from by simp [h]),neg_neg]

theorem shiba_link (i : X) (a s : Bool) :
    act (shiba G o) (link o i (G.next i a) s) = link o i (G.next i a) s := by
  cases s
  · have he : G.sign i * G.sign (G.next i a) = -1 := by rw [G.opposite,mul_neg,G.unit]
    rw [link,act_add,shiba_bond_dn G o (G.ne i a) he,shiba_bond_dn G o (G.ne i a).symm
      ((mul_comm _ _).trans he),add_comm]
  simp only [link,act_add,bilinear,create,destroy,(shiba_gate G o).act_mul,shiba_up]

theorem shiba_hopping : act (shiba G o) (hopping G o) = hopping G o := by
  simp only [hopping,act_sum,shiba_link]

/-- Unshifted Hamiltonians on the full Fock space. The number operator cannot be
replaced by half the volume before specifying a spin sector. -/
theorem shiba_H (t U : ℝ) :
    act (shiba G o) (H G o t (-U)) = H G o t U - (U:ℂ) • N o true := by
  rw [H,H,act_add,act_smul,act_smul,shiba_hopping,shiba_double,Complex.ofReal_neg]
  module

theorem shiba_N_up : act (shiba G o) (N o true) = N o true := by
  simp only [N,act_sum,shiba_n_up]

theorem shiba_N_dn : act (shiba G o) (N o false) = size X • (1 : Operator X) - N o false := by
  simp only [N,act_sum,shiba_n_dn,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    size,Nat.cast_smul_eq_nsmul]

theorem shiba_N : act (shiba G o) (N o true + N o false) =
    size X • (1 : Operator X) + (N o true - N o false) := by
  rw [act_add,shiba_N_up,shiba_N_dn]
  abel

theorem shiba_pair (i : X) : act (shiba G o) (Delta o i) = (G.sign i:ℂ) • minus o i := by
  rw [Delta,destroy,destroy,(shiba_gate G o).act_mul,shiba_dn,shiba_up,Matrix.smul_mul]
  rfl

theorem shiba_CDW (i : X) : act (shiba G o) (CDW o i) = n o i true - n o i false := by
  rw [CDW,act_sub,act_add,shiba_n_up,shiba_n_dn,(shiba_gate G o).one]
  abel

theorem shiba_field : act (shiba G o) (field o) = Mm G o := by
  simp only [field,average,act_smul,act_sum,shiba_pair,Mm,staggered]

theorem shiba_field_adj : act (shiba G o) (field o)ᴴ = Mp G o := by
  rw [act_adj,shiba_field]
  simp only [Mm,Mp,staggered,average,size,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
    adj_minus,Complex.star_def,map_inv₀,map_natCast,Complex.conj_ofReal]

theorem shiba_x : act (shiba G o) (pseudoX o) = Mx G o := by
  rw [pseudoX,act_smul,act_add,shiba_field,shiba_field_adj,Mx_eq]

theorem shiba_y : act (shiba G o) (pseudoY o) = My G o := by
  rw [pseudoY,act_smul,act_sub,shiba_field,shiba_field_adj,My_eq]

theorem shiba_z : act (shiba G o) (pseudoZ G o) = Mz G o := by
  unfold pseudoZ charge Mz sz
  rw [stag_smul]
  simp only [staggered,average,act_smul,act_sum,shiba_CDW]

theorem shiba_charge : act (shiba G o) (charge G o) = (2:ℂ) • Mz G o := by
  rw [← shiba_z,pseudoZ,act_smul,smul_smul]
  norm_num

theorem shiba_condensate {ψ : Ket X} (hs : Singlet o ψ) :
    p o (shiba G o *ᵥ ψ) = 2/3 * q G o ψ := by
  rw [p,ev_post]
  change (ev ψ (act (shiba G o) _)).re = _
  rw [(shiba_gate G o).act_mul,shiba_field_adj,shiba_field]
  exact hs.plus_minus G

end Hubbard.Electron

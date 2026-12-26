module

public import Hubbard.Commutator

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable (G : Lattice X) (o : Ordering X)
variable {A B : X → Operator X}

theorem stag_add (A B : X → Operator X) :
    staggered G (fun i => A i + B i) = staggered G A + staggered G B := by
  simp only [staggered,average,smul_add,Finset.sum_add_distrib]

theorem stag_sub (A B : X → Operator X) :
    staggered G (fun i => A i - B i) = staggered G A - staggered G B := by
  simp only [staggered,average,smul_sub,Finset.sum_sub_distrib]

theorem stag_smul (z : ℂ) (A : X → Operator X) :
    staggered G (fun i => z • A i) = z • staggered G A := by
  unfold staggered average
  simp only [Finset.smul_sum,smul_comm z]

theorem comm_stag (T : Operator X) (A : X → Operator X) :
    bracket T (staggered G A) = staggered G (fun i => bracket T (A i)) := by
  simp only [staggered,average,bracket_smul,bracket_sum]

theorem Mx_eq : Mx G o = (1/2:ℂ) • (Mp G o + Mm G o) := by
  unfold Mx Mp Mm sx
  rw [stag_smul,stag_add]

theorem My_eq : My G o = (-Complex.I/2) • (Mp G o - Mm G o) := by
  unfold My Mp Mm sy
  rw [stag_smul,stag_sub]

theorem sq_spin : sqSpin G o =
    (1/2:ℂ) • (Mp G o * Mm G o + Mm G o * Mp G o) + Mz G o ^ 2 := by
  rw [sqSpin,Mx_eq,My_eq]
  congr 1
  simp only [sq,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [show (-Complex.I/2)*(-Complex.I/2) = -(1/4:ℂ) by
    rw [div_mul_div_comm,neg_mul_neg,Complex.I_mul_I]; norm_num]
  simp only [add_mul,mul_add,mul_sub,sub_mul]
  module

theorem plus_z (i : X) : bracket (TotalPlus o) (sz o i) = (-1:ℂ) • plus o i := by
  simp only [sz,bracket_smul,bracket_sub,n,comm_plus,plus,ite_true,
    Bool.false_eq_true,ite_false,zero_sub,sub_zero]
  module

theorem plus_lower (i : X) : bracket (TotalPlus o) (minus o i) = (2:ℂ) • sz o i := by
  simp only [minus,comm_plus,sz,n,ite_true,Bool.false_eq_true,ite_false]
  module

theorem plus_raise (i : X) : bracket (TotalPlus o) (plus o i) = 0 := by
  simp [plus,comm_plus]

theorem plus_Mz : bracket (TotalPlus o) (Mz G o) = -Mp G o := by
  simp only [Mz,comm_stag,plus_z,stag_smul,Mp]
  rw [neg_one_smul]

theorem plus_Mm : bracket (TotalPlus o) (Mm G o) = (2:ℂ) • Mz G o := by
  simp only [Mm,comm_stag,plus_lower,stag_smul,Mz]

theorem ev_zero_right {M : Type} [Fintype M] {ψ : Wave M} {T : Op M}
    (h : T *ᵥ ψ = 0) (B : Op M) : ev ψ (B*T) = 0 := by
  simp [ev,← Matrix.mulVec_mulVec,h]

theorem ev_zero_left {M : Type} [Fintype M] {ψ : Wave M} {T : Op M}
    (h : Tᴴ *ᵥ ψ = 0) (B : Op M) : ev ψ (T*B) = 0 := by
  have he := ev_adjoint ψ (Bᴴ * Tᴴ)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose,ev_zero_right h,map_zero] at he
  exact he

variable {o} {ψ : Ket X}

theorem Singlet.ward (h : Singlet o ψ) (B : Operator X) : ev ψ (bracket (TotalPlus o) B) = 0 := by
  rw [bracket,ev_sub,ev_zero_right h.1,ev_zero_left (by rw [adj_TotalPlus]; exact h.2),sub_zero]

theorem Singlet.transverse (h : Singlet o ψ) :
    ev ψ (Mp G o * Mm G o) = 2 * ev ψ (Mz G o ^ 2) ∧
    ev ψ (Mm G o * Mp G o) = 2 * ev ψ (Mz G o ^ 2) := by
  have ha := h.ward (Mz G o * Mm G o)
  have hb := h.ward (Mm G o * Mz G o)
  rw [bracket_mul,plus_Mz,plus_Mm,neg_mul,Matrix.mul_smul,← sq] at ha
  rw [bracket_mul,plus_Mz,plus_Mm,mul_neg,Matrix.smul_mul,← sq] at hb
  rw [neg_add_eq_sub,ev_sub,ev_smul,sub_eq_zero] at ha
  rw [← sub_eq_add_neg,ev_sub,ev_smul,sub_eq_zero] at hb
  exact ⟨ha.symm,hb.symm⟩

theorem Singlet.q (h : Singlet o ψ) : Electron.q G o ψ = 3 * (ev ψ (Mz G o ^ 2)).re := by
  rw [Electron.q,sq_spin,ev_add,ev_smul,ev_add,(h.transverse G).1,(h.transverse G).2]
  simp [Complex.mul_re]
  ring

theorem Singlet.plus_minus (h : Singlet o ψ) :
    (ev ψ (Mp G o * Mm G o)).re = 2/3 * Electron.q G o ψ := by
  rw [(h.transverse G).1,h.q G]
  simp
  ring

end Hubbard.Electron

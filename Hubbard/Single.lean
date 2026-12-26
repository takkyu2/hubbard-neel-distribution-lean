module

public import Hubbard.Locality

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange
variable (o : Ordering X)

def Single (ψ : Ket X) := ∀ i, bad i *ᵥ ψ = 0

variable {ψ : Ket X}

theorem Single.good {i : X} (h : Single ψ) : Electron.good i *ᵥ ψ = ψ := by
  rw [Electron.good,Matrix.sub_mulVec,h i,Matrix.one_mulVec,sub_zero]

theorem Single.active (h : Single ψ) (i j : X) : Exchange.active i j *ᵥ ψ = ψ := by
  rw [Exchange.active,← Matrix.mulVec_mulVec,h.good,h.good]

theorem Single.rest (h : Single ψ) {i j : X} (hij : i ≠ j) : Exchange.rest o i j *ᵥ ψ = 0 := by
  rw [rest_eq o hij,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,h.active,sub_self,
    Matrix.mulVec_zero]

theorem Single.opp (h : Single ψ) (σ : Config (Mode X)) (hσ : ψ σ ≠ 0) (i : X) :
    σ (i,true) ≠ σ (i,false) := by
  intro he
  have hb := congrFun (h i) σ
  rw [bad_action,defect,ite_eq_left he,Complex.ofReal_one,one_mul] at hb
  exact hσ hb

theorem Single.half (h : Single ψ) : Half o ψ := by
  apply (half_iff _ _).mpr
  intro σ hσ
  have he (i : X) : (if σ (i,true) then 1 else 0 : ℕ) + (if σ (i,false) then 1 else 0) = 1 := by
    have ho := h.opp σ hσ i
    cases a : σ (i,true) <;> cases b : σ (i,false) <;> simp_all
  simp only [total,count,← Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one]

theorem Single.D (h : Single ψ) : doublons o *ᵥ ψ = 0 := by
  have he : (∑ i : X, bad i) *ᵥ ψ = 0 := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => h i
  rw [sum_bad o,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    h.half o,sub_self,zero_add,Matrix.smul_mulVec] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem D_nonneg (φ : Ket X) : 0 ≤ (ev φ (doublons o)).re := by
  rw [doublons,ev_sum,Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => proj_nn φ ?_ ?_
  · rw [Matrix.conjTranspose_mul,n_adj,n_adj,n_commute]
  have h (s : Bool) : n o i s * n o i s = n o i s := by
    rw [n_eq]
    exact Control.pj_sq _
  rw [← mul_assoc,mul_assoc _ (n o i false),n_commute o i i false true,← mul_assoc,
    h,mul_assoc,h]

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

variable (G : Lattice X) {ψ : Ket X}

theorem excite_adj (i j : X) : (excite o i j)ᴴ = excite o i j := by
  rw [excite,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]

theorem sum_excite_adj : (sum G (excite o))ᴴ = sum G (excite o) := by
  simp only [sum,Matrix.conjTranspose_sum,excite_adj]

theorem Single.diff (h : Single ψ) : (hopping G o - sum G (excite o)) *ᵥ ψ = 0 := by
  rw [← sum_rest,sum,Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun _ _ => h.rest o (G.ne _ _)

theorem killed {R : Operator X} (hr : Rᴴ = R) (h : R *ᵥ ψ = 0) (A : Operator X) :
    ev ψ (bracket R A) = 0 := by
  rw [bracket,ev_sub,ev_zero_left (by rw [hr,h]),ev_zero_right h,sub_zero]

theorem kill_ev {R : Operator X} (h : R *ᵥ ψ = 0) : ev ψ R = 0 := by
  simpa using ev_zero_right h 1

theorem Single.T (h : Single ψ) : ev ψ (hopping G o) = 0 := by
  have he := kill_ev (h.diff o G)
  rw [ev_sub,← D_sum_gen,killed (D_adj o) (h.D o),sub_zero] at he
  exact he

theorem Single.comm (h : Single ψ) (A : Operator X) :
    ev ψ (bracket (hopping G o) A) = ev ψ (bracket (sum G (excite o)) A) := by
  have he := killed (by rw [Matrix.conjTranspose_sub,hopping_adj,sum_excite_adj])
    (h.diff o G) A
  have hi (R S : Operator X) : bracket (R-S) A = bracket R A - bracket S A := by
    unfold bracket
    noncomm_ring
  rw [hi,ev_sub] at he
  exact sub_eq_zero.mp he

end Exchange
end Hubbard.Electron

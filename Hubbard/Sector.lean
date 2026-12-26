module

public import Hubbard.Shiba

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Gate

variable {M : Type} [Fintype M] {U : Op M}

theorem cancel (h : IsGate U) (ψ : Wave M) : Uᴴ *ᵥ U *ᵥ ψ = ψ := by
  rw [Matrix.mulVec_mulVec,show Uᴴ * U = 1 from h,Matrix.one_mulVec]

theorem undo (h : IsGate U) (ψ : Wave M) : U *ᵥ Uᴴ *ᵥ ψ = ψ := by
  rw [Matrix.mulVec_mulVec,h.rev,Matrix.one_mulVec]

theorem injective (h : IsGate U) : Function.Injective U.mulVec :=
  Function.LeftInverse.injective (g := Uᴴ.mulVec) (cancel h)

theorem eigen (h : IsGate U) (A : Op M) (ψ : Wave M) (a : ℂ) :
    A *ᵥ (U *ᵥ ψ) = a • (U *ᵥ ψ) ↔ act U A *ᵥ ψ = a • ψ := by
  rw [← (injective h.adj).eq_iff]
  simp only [act,← Matrix.mulVec_mulVec,Matrix.mulVec_smul,cancel h]

theorem pow (h : IsGate U) (A : Op M) (n : ℕ) : act U (A^n) = (act U A)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,h.one]
  | succ n ih => rw [pow_succ,h.act_mul,ih,pow_succ]

theorem mean (h : IsGate U) (A : Op M) (ψ : Wave M) (k : ℕ) :
    ev (U *ᵥ ψ) (A^k) = ev ψ ((act U A)^k) := by
  rw [← pow h]
  exact ev_post ..

theorem ev_eigen {A : Op M} {ψ : Wave M} {a : ℂ}
    (h : A *ᵥ ψ = a • ψ) (hn : mass ψ = 1) : ev ψ A = a := by
  have he : ev ψ A = ev ψ (a • (1 : Op M)) := by
    simp only [ev,h,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [he,ev_smul,ev_one,hn,Complex.ofReal_one,mul_one]

end Gate

variable (G : Lattice X) (o : Ordering X) (ψ : Ket X)

theorem balanced_iff :
    Balanced o ψ ↔ Half o ψ ∧ N o true *ᵥ ψ = N o false *ᵥ ψ := by
  rw [Half,Matrix.add_mulVec]
  constructor
  · intro h
    rw [h,h,← add_smul,← add_div,add_self_div_two]
    exact ⟨rfl,rfl⟩
  rintro ⟨h,he⟩
  rw [he,← two_smul ℂ] at h
  have hf : N o false *ᵥ ψ = (size X/2) • ψ := by
    rw [← inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0) (N o false *ᵥ ψ),h,smul_smul,
      div_eq_inv_mul]
  intro s
  cases s
  · exact hf
  exact he.trans hf

theorem total_bracket : bracket (TotalPlus o) (TotalMinus o) = N o true - N o false := by
  simp only [TotalMinus,minus,bracket_sum,comm_plus,ite_true,Bool.false_eq_true,ite_false,
    Finset.sum_sub_distrib,N,n]

theorem shiba_half_iff : Half o (shiba G o *ᵥ ψ) ↔ N o true *ᵥ ψ = N o false *ᵥ ψ := by
  rw [Half,Gate.eigen (shiba_gate G o),shiba_N,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,Matrix.sub_mulVec,add_eq_left,sub_eq_zero]

theorem shiba_balanced_iff : Balanced o (shiba G o *ᵥ ψ) ↔ Balanced o ψ := by
  unfold Balanced
  simp only [Gate.eigen (shiba_gate G o)]
  have he : ∀ (v : Ket X), size X • ψ - v = (size X/2) • ψ ↔ v = (size X/2) • ψ := by
    intro v
    have hh : size X • ψ = (size X/2) • ψ + (size X/2) • ψ := by
      rw [← add_smul,← add_div,add_self_div_two]
    rw [sub_eq_iff_eq_add,hh,add_right_inj,eq_comm]
  simp only [Bool.forall_bool,shiba_N_up,shiba_N_dn,Matrix.sub_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,he]

theorem shiba_energy (t U : ℝ) (hn : mass ψ = 1) (hb : Balanced o ψ) :
    energy G o t (-U) (shiba G o *ᵥ ψ) = energy G o t U ψ - U * (Fintype.card X / 2 : ℝ) := by
  rw [energy,energy,ev_post]
  change (ev ψ (act (shiba G o) (H G o t (-U)))).re = _
  rw [shiba_H,ev_sub,ev_smul,Gate.ev_eigen (hb true) hn]
  simp [size,Complex.mul_re]

theorem shiba_balanced_ground_iff (t U : ℝ) :
    BalancedGround G o t (-U) (shiba G o *ᵥ ψ) ↔ BalancedGround G o t U ψ := by
  unfold BalancedGround
  rw [act_norm (shiba_gate G o),shiba_balanced_iff]
  apply and_congr_right
  intro hn
  apply and_congr_right
  intro hb
  constructor
  · intro h φ hφ hφb
    have hh := h _ ((act_norm (shiba_gate G o) φ).trans hφ)
      ((shiba_balanced_iff G o φ).mpr hφb)
    rwa [shiba_energy G o ψ t U hn hb,shiba_energy G o φ t U hφ hφb,sub_le_sub_iff_right] at hh
  intro h φ hφ hφb
  let χ := (shiba G o)ᴴ *ᵥ φ
  have hχ : mass χ = 1 := (act_norm (shiba_gate G o).adj φ).trans hφ
  have he : shiba G o *ᵥ χ = φ := Gate.undo (shiba_gate G o) φ
  have hχb := (shiba_balanced_iff G o χ).mp (he.symm ▸ hφb)
  rw [← he,shiba_energy G o ψ t U hn hb,shiba_energy G o χ t U hχ hχb,sub_le_sub_iff_right]
  exact h χ hχ hχb

variable {G o ψ}

theorem Singlet.balanced (h : Singlet o ψ) (hh : Half o ψ) : Balanced o ψ := by
  refine (balanced_iff o ψ).mpr ⟨hh,?_⟩
  rw [← sub_eq_zero,← Matrix.sub_mulVec,← total_bracket,bracket,Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h.1,h.2,Matrix.mulVec_zero,Matrix.mulVec_zero,
    sub_zero]

theorem Ground.balanced {t U : ℝ} (h : Ground G o t U ψ) (hb : Balanced o ψ) :
    BalancedGround G o t U ψ :=
  ⟨h.1,hb,fun φ hn hφ => h.2.2 _ hn ((balanced_iff o φ).mp hφ).1⟩

theorem Ground.shiba {t U : ℝ} (h : Ground G o t U ψ) (hs : Singlet o ψ) :
    BalancedGround G o t (-U) (shiba G o *ᵥ ψ) ∧
      p o (shiba G o *ᵥ ψ) = 2/3 * q G o ψ :=
  ⟨(shiba_balanced_ground_iff G o ψ t U).mpr (h.balanced (hs.balanced h.2.1)),
    shiba_condensate G o hs⟩

end Hubbard.Electron

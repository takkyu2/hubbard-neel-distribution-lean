module

public import Hubbard.BoxRotation

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

variable {v a : Site L → ℝ} {m d : ℝ}

def Wins (F : Operator Y) (ψ : Ket Y) := mass ψ = 1 ∧ (ev ψ F).re = pressure F

theorem wins_box (S : Finset (Bond L)) (r : ℝ) (v a : Y → ℝ) :
    ∃ φ : Ket Y, Wins (box he S r v a) φ := by
  obtain ⟨φ,hn,hh⟩ := (box_peak he S r v a).attained
  exact ⟨φ,hn,hh⟩

theorem box_local (hr : 0 ≤ r) (hw : Wins (box he S r v a) ψ) (i : Y) :
    (ev ψ (bad i)).re / 4 + a i * (1 - (ev ψ (Xsite Γ i)).re) ≤ |v i| + 4096*r^2 := by
  have hk (e : Bond L) (b : Bool) : |onBonds S r e b| ≤ 2*r := by
    unfold onBonds
    split <;> simp [abs_of_nonneg hr] <;> linarith
  have hh := local_peak (four_square he) (by norm_num : (0:ℝ) < 1) hk
    (network_peak Γ 1 (onBonds S r) v a) hw.1 hw.2 i
  rw [div_one] at hh
  linarith only [hh]

theorem box_sparse (hr : 0 ≤ r) (hw : Wins (box he S r v a) ψ)
    (hm : 0 ≤ m) (hf : Fields r m v a) (ha : ∀ i, 0 ≤ a i) :
    Sparse ψ ((m + 130)*r) := by
  intro i
  have ht := box_local he hr hw i
  have hx : 0 ≤ 1 - (ev ψ (Xsite Γ i)).re :=
    sub_nonneg.mpr ((le_abs_self _).trans (Xle Γ i hw.1))
  have hh : (ev ψ (bad i)).re ≤ 4*(m+4096)*r^2 := by
    linarith only [ht,mul_nonneg (ha i) hx,hf i,abs_nonneg (a i)]
  have hb : (ev ψ (bad i)).re ≤ ((m+130)*r)^2 := by
    rw [mul_pow]
    exact hh.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg m]) (sq_nonneg _))
  rw [← mass_proj ψ (bad_adj i) (bad_sq i),← Bound.vec_mass] at hb
  exact le_of_sq_le_sq hb (by positivity)

def Held (ψ : Ket Y) (i : Y) (d : ℝ) :=
  ‖Bound.vector ((1-Xsite Γ i) *ᵥ ψ)‖ ≤ d

theorem held_of_energy (hn : mass ψ = 1) (i : Y)
    (hd : 0 ≤ d) (hx : 2*(1-(ev ψ (Xsite Γ i)).re) ≤ d^2) : Held he ψ i d := by
  unfold Held
  apply le_of_sq_le_sq _ hd
  rw [Bound.vec_mass,← Complex.ofReal_re (mass _),← ev_square,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,Xadj,sub_mul,one_mul,mul_sub,mul_one,Xsq,ev_sub,ev_sub,ev_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,ev_one,hn,Complex.ofReal_re]
  linarith only [hx,good_le i hn]

theorem box_held (hr : 0 ≤ r) (hw : Wins (box he S r v a) ψ) (i : Y) (hd : 0 ≤ d)
    (hv : v i = 0) (ha : 0 < a i) (hx : 8192*r^2 ≤ a i*d^2) : Held he ψ i d := by
  have ht := box_local he hr hw i
  rw [hv,abs_zero] at ht
  apply held_of_energy he hw.1 i hd
  apply le_of_mul_le_mul_left _ ha
  linarith only [hx,ht,proj_nn ψ (bad_adj i) (bad_sq i)]

theorem backward_held (C : Finset (Bond L)) (hn : mass ψ = 1) (hr : 0 ≤ r)
    (i : Y) (h : Held he (forward he C r *ᵥ ψ) i d) :
    Held he ψ i (d + 16*C.card*r) := by
  have hx : ‖1 - Xsite Γ i‖ ≤ 2 :=
    (Bound.sub (show ‖(1:Operator Y)‖ ≤ 1 from norm_one.le)
      (norm_good i (Xadj Γ i) (Xsq Γ i))).trans_eq (by norm_num)
  exact (forward_control he C hn hr hx).trans ((add_le_add h le_rfl).trans_eq (by ring))

end LocalTurn
end Hubbard

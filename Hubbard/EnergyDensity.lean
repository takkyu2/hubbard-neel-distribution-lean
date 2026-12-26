module

public import Hubbard.Sparse

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


open Exchange XY.Square

variable {G : Lattice X} {o : Ordering X} {V : Operator X}

theorem Decode.hop (h : Decode G o V) (i j : X) :
    act V (XY.hop (up X i) (up X j)) = flipHop o G i j := by
  rw [XY.hop,h.unit.act_mul,h.letters,h.letters]
  rfl

theorem Decode.bond (h : Decode G o V) (ψ : Ket X) (i j : X) :
    2 * (ev ψ (effective o G i j)).re =
      mass ψ - 4 * (ev (V *ᵥ ψ) (Torus.exchange (up X i) (up X j))).re := by
  have he (A : Operator X) : ev (V *ᵥ ψ) A = ev ψ (act V A) := ev_post ..
  have hf : (flipHop o G i j)ᴴ = flipHop o G j i := by
    rw [flipHop,flipHop,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hi (k : X) : flipHop o G k k = n o k true := lift_occ ..
  rw [Torus.exchange_form,act_norm h.unit]
  simp only [pair,joint,pureMoments,hop_word,joint_word,he,h.hop,h.unit.act_mul,hi,
    effective,diagonal,ev_sub,ev_add,Complex.sub_re,Complex.add_re]
  rw [n_commute o j i true true,← hf,ev_adjoint,Complex.conj_re]
  ring

end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

open XY.Square Electron.Exchange
namespace Box
variable {L : ℕ} (ψ : Ket (Site L))

theorem sum_real (w : Word Cell) :
    XY.volume L * (mean ψ w).re =
      ∑ x : Site L, (Axis.Moments (up _) ψ (relabel (shiftMap L x) w)).re := by
  rw [mean_apply,← Complex.ofReal_inv, Complex.re_ofReal_mul,Complex.re_sum,
    mul_inv_cancel_left₀ (volume_pos _).ne']

theorem bond (hn : mass ψ = 1) (y : Cell) :
    XY.volume L * ((corr (mean ψ) 0 y).re + zz (mean ψ) 0 y) =
      ∑ x : Site L, (ev ψ (Torus.exchange (up _ x) (up _ (x + project L y)))).re := by
  rw [zz,corr,joint,corr,corr,mul_add,mul_add,mul_sub,← mul_div_assoc,mul_add,
    sum_real,sum_real,sum_real,sum_real]
  simp only [Torus.exchange_form,hn,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [XY.volume,Axis.Moments,pair,joint,relabel,shiftMap]
  ring

theorem energy (hn : mass ψ = 1) :
    XY.volume L * heisEnergy (mean ψ) = ∑ x : Site L, ∑ a,
      (ev ψ (Torus.exchange (up _ x) (up _ (x + project L (step a))))).re := by
  rw [heisEnergy,Finset.mul_sum,Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => bond ψ hn _

end Box
end Hubbard

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he
local notation "Y" => Site L



theorem effective_sum {ψ : Ket (Site L)} (hn : mass ψ = 1) {V : Operator (Site L)}
    (h : Decode G o V) :
    2 * (ev ψ (sum G (effective o G))).re =
      XY.volume L * (2 - 4 * heisEnergy (Box.mean (V *ᵥ ψ))) := by
  have he := Box.energy (V *ᵥ ψ) ((act_norm h.unit ψ).trans hn)
  rw [sum,Fintype.sum_prod_type,mul_sub,mul_left_comm (XY.volume L) (4:ℝ),he]
  simp only [ev_sum,Complex.re_sum,Finset.mul_sum,tip,h.bond,hn,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_bool]
  change _ - _ = _
  simp only [squareBox,XY.volume]
  push_cast
  ring

theorem single_gain {ψ : Ket (Site L)} (hn : mass ψ = 1) (hs : Single ψ)
    {V : Operator (Site L)} (h : Decode G o V) :
    gain G o ψ = XY.volume L * (2 - 4 * heisEnergy (Box.mean (V *ᵥ ψ))) := by
  have hb := hs.sparse.gain he o hn le_rfl
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at hb
  exact hb.trans (effective_sum he o hn h)

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)


theorem spin_estimate :
    |Exchange.gain s.G s.o s.v / XY.volume s.L - (2 - 4 * heisEnergy s.state)| ≤
      2048 * Real.sqrt s.loss := by
  have hv := volume_pos s.L
  have hh := s.gain_estimate
  rw [Exchange.effective_sum s.even s.o s.gs.1 s.dec] at hh
  rw [div_sub' hv.ne',abs_div,abs_of_pos hv,div_le_iff₀ hv]
  exact hh.trans_eq (by ring)

end Sample
end Hubbard

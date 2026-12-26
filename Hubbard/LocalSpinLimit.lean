module

public import Hubbard.SpinWordError
public import Hubbard.UniqueMinimum

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.SpinWords
open Electron Electron.Exchange Electron.Charge LocalTurn
variable {X : Type} [Fintype X] {A : Operator X} {o : Electron.Ordering X}
  {G : Electron.Lattice X} {ψ : Ket X} {L : ℕ} {he : Even (L+3)} {C : ℝ}

theorem moved_word {o' : Electron.Ordering X} {U : Operator X} {f : X ≃ X}
    (h : Moved o o' f U) (w : Word X) :
    act U (physical o (relabel f w)) = physical o' w := by
  induction w with
  | nil => exact h.gate.one
  | cons ib w ih =>
    change act U (bilinear o (f ib.1) ib.2 (f ib.1) (!ib.2) * physical o (relabel f w)) =
      bilinear o' ib.1 ib.2 ib.1 (!ib.2) * physical o' w
    rw [h.gate.act_mul,h.bilin,ih]

theorem translation (s : Sample) (w : Word Cell) (x : s.sites) :
    ev s.v (physical s.o (relabel (shiftMap s.L x) w)) =
      ev s.v (physical s.o (relabel (project s.L) w)) := by
  obtain ⟨U,hU⟩ := moved s.o s.o (Equiv.addLeft x)
  have hh := hU.expect (square_sym s.even x) s.gs (volume_even s.even)
    (square_connected s.even) s.ht s.hu (squareMatching s.even) s.gs
    (physical s.o (relabel (Equiv.addLeft x) (relabel (project s.L) w)))
  rw [moved_word hU,relabel_comp] at hh
  exact hh

def expectation (s : Sample) (w : Word Cell) :=
  ev s.v (physical s.o (relabel (project s.L) w))

theorem from_state (s : Sample) (w : Word Cell) :
    ‖expectation s w - s.state w‖ ≤ w.length * s.loss := by
  let F := fun x : s.sites => Axis.Moments (up _) s.encoded (relabel (shiftMap s.L x) w)
  have hv := volume_pos s.L
  have ht (x : s.sites) : ‖expectation s w - F x‖ ≤ w.length * s.loss := by
    have h := word_error s (relabel (shiftMap s.L x) w)
    rw [translation,show (relabel (shiftMap s.L x) w).length = w.length by simp [relabel]] at h
    exact h
  have hb := norm_sum_le_of_le Finset.univ (fun x _ => ht x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  have he : (XY.volume s.L : ℂ)⁻¹ * (∑ x, (expectation s w - F x)) =
      expectation s w - s.state w := by
    rw [Finset.sum_sub_distrib,mul_sub,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Sample.state,Box.mean_apply]
    congr 1
    rw [← mul_assoc,XY.volume,Complex.ofReal_natCast,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_pos.ne' : (Fintype.card s.sites:ℂ) ≠ 0),one_mul]
  rw [← he,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  exact (inv_mul_le_iff₀ hv).mpr hb

theorem decoded_limit {ω : XY.State} (hw : HeisMin ω) (hi : Isotropic ω)
    {s : ℕ → Sample} (hs : Strong s) :
    Tendsto (fun n => (s n).state) atTop (𝓝 ω) := by
  intro U hU
  apply recover_eventual
  intro f hf
  obtain ⟨g,η,hg,_,hj,ht⟩ := (hs.comp hf).state_subseq
  have hm := minimum_limit _ ((hs.comp hf).comp hg) η ht
  rw [Problem.minimum_unique hm hj hw hi] at ht
  exact ⟨g,ht.eventually hU⟩

theorem physical_limit {ω : State} (hw : HeisMin ω) (hi : Isotropic ω)
    {s : ℕ → Sample} (hs : Strong s) (w : Word Cell) :
    Tendsto (fun n => expectation (s n) w) atTop (𝓝 (ω w)) := by
  have h := (tendsto_pi_nhds.mp (decoded_limit hw hi hs)) w
  have hz : Tendsto (fun n => expectation (s n) w - (s n).state w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun _ => norm_nonneg _) (fun n => from_state (s n) w)
    simpa only [mul_zero] using (defects_vanish s hs).const_mul (w.length : ℝ)
  simpa using hz.add h

end Hubbard.SpinWords

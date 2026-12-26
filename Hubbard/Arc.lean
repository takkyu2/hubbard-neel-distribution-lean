module

public import Hubbard.Exposure
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate
namespace Hubbard.Arc
open Complex
variable {a : ℂ} {D ε b : ℝ}

def kick (ε : ℝ) (x w : ℂ) := (I*w/ε-1)*↑(log (1+x)).re

def wheel (ε : ℝ) (x w : ℂ) := exp (log (1+x) + kick ε x w)

theorem wheel_zero (ε : ℝ) (w : ℂ) : wheel ε 0 w = 1 := by simp [wheel,kick]

theorem wheel_diff (ε : ℝ) (x : ℂ) : Differentiable ℂ (wheel ε x) := by
  unfold wheel kick
  fun_prop

theorem wheel_real (ε : ℝ) (x : ℂ) (w : ℝ) : ‖wheel ε x w‖ = 1 := by
  rw [wheel,norm_exp]
  simp [kick,Complex.div_ofReal_re]

theorem nonzero {x : ℂ} (hx : ‖x‖ ≤ 1/2) : 1 + x ≠ 0 := by
  intro h
  have hh : x = -1 := eq_neg_of_add_eq_zero_left (add_comm x 1 |>.trans h)
  rw [hh,norm_neg,norm_one] at hx
  norm_num at hx

theorem wheel_value (hε : 0 < ε) (hx : ‖a‖ ≤ 1/2) :
    wheel ε a (-I*ε) = 1+a := by
  have ht : I*(-I*ε)/(ε:ℂ) = 1 := by
    rw [← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul,div_self]
    exact ofReal_ne_zero.mpr hε.ne'
  simp only [wheel,kick,ht,sub_self,zero_mul,add_zero,exp_log (nonzero hx)]


theorem log_error (hx : ‖a‖ ≤ 1/2) : ‖log (1+a) - a‖ ≤ ‖a‖ ^ 2 := by
  apply (norm_log_one_add_sub_self_le (hx.trans_lt (by norm_num))).trans
  have hi : (1-‖a‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖a‖)]
    linarith
  simpa using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi
    (sq_nonneg ‖a‖)) (by norm_num : (0:ℝ) ≤ 2)

theorem log_real (hx : ‖a‖ ≤ 1/2) : |(log (1+a)).re| ≤ |a.re| + ‖a‖ ^ 2 := by
  have ht := (abs_re_le_norm _).trans (log_error hx)
  rw [sub_re] at ht
  convert abs_add_le a.re ((log (1+a)).re - a.re) |>.trans
    (add_le_add le_rfl ht) using 2
  ring_nf


variable {η : ℝ} {w : ℂ}

theorem small (hε : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/16)
    (hx : ‖a‖ ≤ η*ε) : ‖a‖ ≤ 1/2 :=
  hx.trans ((mul_le_of_le_one_right hη hε).trans (hη'.trans (by norm_num)))

theorem kick_bound (hε : 0 < ε) (he : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/16)
    (hx : ‖a‖ ≤ η*ε) (ha : |a.re| ≤ η*ε*‖a‖) (hw : ‖w‖ ≤ 1) :
    ‖kick ε a w‖ ≤ 4*η*‖a‖ := by
  have h1 : ‖I*w/ε-1‖ ≤ 2/ε := by
    apply (norm_sub_le ..).trans
    rw [norm_div,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos hε,norm_one]
    rw [div_add',div_le_div_iff_of_pos_right hε]
    · linarith
    · exact hε.ne'
  have h2 : |(log (1+a)).re| ≤ 2*(η*ε*‖a‖) := (log_real (small he hη hη' hx)).trans (by
    nlinarith [mul_le_mul_of_nonneg_right hx (norm_nonneg a)])
  rw [kick,norm_mul,norm_real,Real.norm_eq_abs]
  refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring


theorem wheel_error (hε : 0 < ε) (he : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/16)
    (hx : ‖a‖ ≤ η*ε) (ha : |a.re| ≤ η*ε*‖a‖) (hw : ‖w‖ ≤ 1) :
    ‖wheel ε a w - 1 - a‖ ≤ 16*η*‖a‖ := by
  have h0 := small he hη hη' hx
  have hk := kick_bound hε he hη hη' hx ha hw
  have hk1 : ‖kick ε a w‖ ≤ 1 := hk.trans (by nlinarith)
  have h1 : ‖1+a‖ ≤ 2 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_one]
    linarith
  rw [wheel,exp_add,exp_log (nonzero h0),sub_sub,← mul_sub_one,norm_mul]
  have ht := (norm_exp_sub_one_le hk1).trans (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2))
  exact (mul_le_mul h1 ht (norm_nonneg _) (by norm_num)).trans_eq (by ring)


def source (D ε : ℝ) (a w : ℂ) : ℂ := D*(wheel ε (a/D) w - 1)

theorem source_zero (D ε : ℝ) (w : ℂ) : source D ε 0 w = 0 := by
  simp [source,wheel_zero]

theorem source_diff (D ε : ℝ) (a : ℂ) : Differentiable ℂ (source D ε a) :=
  (differentiable_const _).mul ((wheel_diff ε (a/D)).sub (differentiable_const 1))

theorem div_bounds (hD : 0 < D) (h1 : D ≤ 1) (he : 0 < ε) (hη : 0 ≤ η)
    (ha : ‖a‖ ≤ η*ε*D) (hb : |a.re| ≤ η*ε*D*‖a‖) :
    ‖a/D‖ ≤ η*ε ∧ |(a/D).re| ≤ η*ε*‖a/D‖ := by
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hD,div_ofReal_re,abs_div,abs_of_pos hD,
    ← mul_div_assoc,div_le_div_iff_of_pos_right hD,div_le_iff₀ hD]
  exact ⟨ha, hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) h1) (norm_nonneg _))⟩

theorem source_exact (hD : 0 < D) (hε : 0 < ε) (ha : ‖a/D‖ ≤ 1/2) :
    source D ε a (-I*ε) = a := by
  rw [source,wheel_value hε ha,add_sub_cancel_left]
  exact mul_div_cancel₀ a (ofReal_ne_zero.mpr hD.ne')

theorem source_error (hD : 0 < D) (h1 : D ≤ 1)
    (hε : 0 < ε) (he : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/16)
    (ha : ‖a‖ ≤ η*ε*D) (hb : |a.re| ≤ η*ε*D*‖a‖) (hw : ‖w‖ ≤ 1) :
    ‖source D ε a w - a‖ ≤ 16*η*‖a‖ := by
  obtain ⟨hx,hy⟩ := div_bounds hD h1 hε hη ha hb
  have ht := wheel_error hε he hη hη' hx hy hw
  have hz : source D ε a w - a = D*(wheel ε (a/D) w - 1 - a/D) := by
    rw [source,mul_sub (D:ℂ) _ (_ / _),mul_div_cancel₀ _ (ofReal_ne_zero.mpr hD.ne')]
  rw [hz,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hD]
  refine (mul_le_mul_of_nonneg_left ht hD.le).trans_eq ?_
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hD]
  field_simp

end Hubbard.Arc


noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Pieces Arc Motion
variable {L : ℕ} {he : Even (L+3)} {t u e T R D ε η : ℝ}
    {a : Field X} {w : ℂ}

structure Slim (a : Field X) (b : ℝ) : Prop where
  size : ∀ p, ‖a p‖ ≤ b
  real : ∀ p, |(a p).re| ≤ b*‖a p‖

def turn (D ε : ℝ) (a : Field X) (w : ℂ) : Field X := fun p => source D ε (a p) w

omit [Fintype X] in
theorem Slim.mono {b c : ℝ} (h : Slim a b) (hbc : b ≤ c) : Slim a c :=
  ⟨fun p => (h.size p).trans hbc,fun p => (h.real p).trans
    (mul_le_mul_of_nonneg_right hbc (norm_nonneg _))⟩

omit [Fintype X] in
theorem turn_local {Y : Finset X} (ha : Local Y a) : Local Y (turn D ε a w) := by
  intro p hp
  rw [turn,ha p hp,source_zero]

theorem Slim.fee_bound {b : ℝ} (h : Slim a b) :
    fee t u T a (imag a) ≤ (8*(T * speed t u 1) + 4*b)*weight a := by
  rw [fee,weight_imag_eq]
  have hb : ∑ p, |(a p).re| ≤ b*weight a := by
    rw [weight,Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => h.real p
  linarith



omit [Fintype X] in
theorem Slim.turn_exact (h : Slim a (η*ε*D))
    (hD : 0 < D) (h1 : D ≤ 1)
    (hε : 0 < ε) (he : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/16) :
    turn D ε a (-Complex.I*ε) = a := by
  funext p
  exact source_exact hD hε (small he hη hη'
    (div_bounds hD h1 hε hη (h.size p) (h.real p)).1)

theorem Slim.turn_control (h : Slim a (η*ε*D))
    (hD : 0 < D) (h1 : D ≤ 1)
    (hε : 0 < ε) (he : ε ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1/16) (hw : ‖w‖ ≤ 1)
    (ht : 0 ≤ T) :
    fee t u T (turn D ε a w) (imag (turn D ε a w)) ≤
      (16*(T * speed t u 1) + 68*η)*weight a := by
  have hh (p) : ‖turn D ε a w p - a p‖ ≤ 16*η*‖a p‖ :=
    source_error hD h1 hε he hη hη' (h.size p) (h.real p) hw
  have hr : η*ε*D ≤ η :=
    (mul_le_of_le_one_right (by positivity) h1).trans (mul_le_of_le_one_right hη he)
  have hb : ∑ p, |(turn D ε a w p).re| ≤ 17*η*weight a := by
    rw [weight,Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have ha := (Complex.abs_re_le_norm _).trans (hh p)
    rw [Complex.sub_re] at ha
    have hc := (h.mono hr).real p
    rw [abs_le] at ha hc ⊢
    constructor <;> linarith
  have hs : weight (turn D ε a w) ≤ 2*weight a := by
    rw [weight,weight,Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    nlinarith only [norm_le_norm_sub_add (turn D ε a w p) (a p),hh p,hη',norm_nonneg (a p)]
  rw [fee,weight_imag_eq]
  linarith only [hb,mul_le_mul_of_nonneg_right hs (mul_nonneg ht (speed_nonneg 1 t u))]


end Signal
end Record
end Hubbard.Electron

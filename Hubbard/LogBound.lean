module

public import Hubbard.ReadTiming

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Electron.Charge

open Real
variable {a b u v x y z : ℝ} {m q : ℕ}



def LogLe (x a : ℝ) := |x| ≤ Real.exp a

namespace LogLe

theorem out (h : LogLe x a) : x ≤ exp a := (le_abs_self _).trans h

theorem of_nonneg (hx : 0 ≤ x) (h : x ≤ exp a) : LogLe x a := by
  rwa [LogLe,abs_of_nonneg hx]

theorem exact_exp (a : ℝ) : LogLe (exp a) a := of_nonneg (exp_pos a).le le_rfl

theorem self (x : ℝ) (hx : 0 ≤ x) : LogLe x x :=
  of_nonneg hx (by linarith only [add_one_le_exp x])

theorem mono (h : LogLe x a) (ha : a ≤ b) : LogLe x b := le_trans h (exp_le_exp.mpr ha)

theorem times (h : LogLe x a) (g : LogLe y b) : LogLe (x*y) (a+b) := by
  rw [LogLe,abs_mul,exp_add]
  exact mul_le_mul h g (abs_nonneg _) (exp_pos _).le

theorem power (h : LogLe x a) (m : ℕ) : LogLe (x^m) (m*a) := by
  rw [LogLe,abs_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem plus (h : LogLe x a) (g : LogLe y b) (hu : 2 ≤ exp u)
    (ha : a+u ≤ v) (hb : b+u ≤ v) : LogLe (x+y) v := by
  have h₁ := h.mono (le_sub_iff_add_le.mpr ha)
  have h₂ := g.mono (le_sub_iff_add_le.mpr hb)
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← two_mul,exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_left hu (exp_pos _).le

theorem over_exp (h : LogLe x a) (u : ℝ) : LogLe (x/exp u) (a-u) := by
  rw [LogLe,abs_div,abs_of_pos (exp_pos _),exp_sub]
  exact div_le_div_of_nonneg_right h (exp_pos _).le

theorem by_product (h : LogLe x a) (ha : 0 ≤ y) (hu : exp u ≤ y) :
    LogLe (x/y) (a-u) := by
  rw [LogLe,abs_div,abs_of_nonneg ha,exp_sub]
  exact (div_le_div_of_nonneg_right h ha).trans
    (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hu)

end LogLe



theorem LogLe.half (q : ℕ) : LogLe (1/2^q) (-(q:ℝ)/2) := by
  have h : LogLe (1/2) (-1/2) :=
    of_nonneg (by norm_num) (by linarith only [add_one_le_exp (-1/2)])
  simpa only [div_pow,one_pow,show (q:ℝ)*(-1/2) = -q/2 by ring] using h.power q

theorem LogLe.intro_log (hx : 0 < x) : LogLe x (log x) :=
  of_nonneg hx.le (exp_log hx).ge

theorem LogLe.scaled (h : LogLe x a) (hb : a ≤ b) {v : ℝ} (hv : exp b = v) :
    x ≤ v := (h.mono hb).out.trans_eq hv


end Hubbard.Electron.Charge

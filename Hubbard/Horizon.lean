module

public import Hubbard.Outlay

@[expose] public section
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
open TimedInput Cube.Rates
namespace Bounds
variable {k H n M b j : ℕ} {A t h x y z s τ T R ε η ξ C : ℝ}
    {K : Kit (2*(H*n)) n τ}


structure Horizon (k n : ℕ) (x y z s : ℝ) : Prop where
  large : 1280*((k:ℝ)+3) ≤ s
  tall : 100*s ≤ y
  wide : Real.exp (82*s) ≤ z
  accuracy : 4*x ≤ (n:ℝ)*s

variable (a : Horizon k n x y z s)
include a

theorem Horizon.pos : 0 < s := by linarith [a.large,Nat.cast_nonneg (α:=ℝ) k]

theorem Horizon.threshold : 1280 ≤ Real.exp s :=
  exp_ge (by linarith [a.large,Nat.cast_nonneg (α:=ℝ) k])

theorem Horizon.small {d : ℝ} (hd : d ≤ -1) : Real.exp (d*s) ≤ 1/1280 := by
  apply (Real.exp_le_exp.mpr (show d*s ≤ -s by nlinarith [a.pos])).trans
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num) a.threshold



theorem Horizon.next {d e f : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1280) (hf : e+1 ≤ f) :
    d*Real.exp (e*s) ≤ Real.exp (f*s) := by
  exact (times hd (hd'.trans a.threshold) le_rfl).trans
    (Real.exp_le_exp.mpr (by nlinarith [a.pos]))

theorem Horizon.temporal :
    12*Real.exp (-45*s) ≤ Real.exp (-30*s) ∧
    4*Real.exp (-45*s)+2*Real.exp (-35*s) ≤ Real.exp (-30*s) ∧
    2*Real.exp (-45*s) < Real.exp (-35*s) := by
  have h1 : 12*Real.exp (-45*s) ≤ Real.exp (-35*s) :=
    a.next (by norm_num) (by norm_num) (by norm_num)
  have h2 : 3*Real.exp (-35*s) ≤ Real.exp (-30*s) :=
    a.next (by norm_num) (by norm_num) (by norm_num)
  have he := Real.exp_pos (-45*s)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Horizon.accurate :
    4*Real.exp (-45*s)/Real.exp (-35*s) ≤ Real.exp (-s) ∧
    4*Real.exp (-10*s) ≤ Real.exp (-s) := by
  have hv := a.next (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
    (by norm_num : (-10:ℝ)+1 ≤ -1)
  rw [neg_one_mul] at hv
  refine ⟨?_,hv⟩
  rw [mul_div_assoc,← Real.exp_sub,show -45*s - -35*s = -10*s by ring]
  exact hv

theorem Horizon.coeff :
    Real.exp (-86*s) ≤ Real.exp (-30*s)*Real.exp (-10*s)*(Real.exp (-45*s)*1/2) := by
  have hv := a.next (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
    (by norm_num : (-86:ℝ)+1 ≤ -85)
  rw [mul_one,← mul_div_assoc,← Real.exp_add,← Real.exp_add,
    show -30*s+ -10*s+ -45*s = -85*s by ring]
  linarith



omit a in
theorem speed_max (ht : 0 < t) (ht' : t ≤ 1) (m : ℕ) :
    speed t 1 m ≤ 320*((m:ℝ)+1) := by
  unfold speed
  have hv := mul_le_mul_of_nonneg_right (Cube.Choice.rate ht ht')
    (show (0:ℝ) ≤ m+1 by positivity)
  linarith

theorem Horizon.run (ht : 0 < t) (ht' : t ≤ 1) {m : ℕ} (hm : m ≤ k+2) :
    Real.exp (-30*s)*speed t 1 m ≤ 1/2 := by
  have hk : (m:ℝ)+1 ≤ k+3 := by exact_mod_cast (show m+1 ≤ k+3 by omega)
  have hu : 2*speed t 1 m ≤ Real.exp (30*s) :=
    exp_ge (by linarith [speed_max ht ht' m,a.large,a.pos])
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem Horizon.rate (H : ℕ) (ht : 0 < t) (ht' : t ≤ 1) :
    (4*Real.exp (-45*s)+3*H*Cube.Choice.radius H)*Support.rate t 1 ≤ 1/2 := by
  have hp := Cube.Choice.pos H
  have h1 : H*Cube.Choice.radius H ≤ 1/320 := by
    rw [Cube.Choice.radius];field_simp;linarith
  have h2 := a.small (by norm_num : (-45:ℝ) ≤ -1)
  apply (mul_le_mul_of_nonneg_left (Cube.Choice.rate ht ht') (by positivity)).trans
  linarith


end Bounds
end Signal
end Record
end Hubbard.Electron

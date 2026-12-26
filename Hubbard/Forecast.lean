module

public import Hubbard.Transfer
public import Hubbard.Moderate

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

theorem split {a b u v w : ℝ} (ha : a ≤ Real.exp u) (hb : b ≤ Real.exp v)
    (hu : u+1 ≤ w) (hv : v+1 ≤ w) : a+b ≤ Real.exp w := by
  have hr := Real.exp_le_exp.mpr (show u ≤ w-1 by linarith)
  have hs := Real.exp_le_exp.mpr (show v ≤ w-1 by linarith)
  have hd : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply (add_le_add (ha.trans hr) (hb.trans hs)).trans
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add];congr 1;ring)



theorem labor_bound {V : ℝ} (hv : 0 ≤ V) (hv' : V ≤ Real.exp (14*z))
    (hc : C ≤ z) (hn : (n:ℝ) ≤ z) (hz : 8 ≤ z) :
    allowance 4 C C (Real.exp (6*n)*Real.exp (6*n)*V) ≤ Real.exp (30*z) := by
  have he := Real.exp_le_exp.mpr hc
  have hf := Real.exp_le_exp.mpr (show (6:ℝ)*n ≤ 6*z by linarith)
  have hg := times (by positivity) (times (by positivity) hf hf) hv'
  have hi : 2 ≤ Real.exp z := exp_ge (by linarith)
  have hj : 4 ≤ Real.exp z := exp_ge (by linarith)
  exact split (times (by norm_num) hj he)
    (split (w:=29*z) hg (times (by positivity)
      (times (by norm_num) hi hg) he) (by linarith) (by linarith))
    (by linarith) (by linarith)

theorem loss_bound {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ Real.exp (-s))
    (hs : 0 < s) (hx : 4*x ≤ (n:ℝ)*s)
    (hc : C ≤ z) (hn : (n:ℝ) ≤ z) (hz : 8 ≤ z) :
    loss n C v ≤ Real.exp (8*z-4*x) := by
  have hm := power hv hv' (n+1)
  have ht : v^(n+1) ≤ Real.exp (-(4*x)) := by
    apply hm.trans;rw [Real.exp_le_exp,Nat.cast_add,Nat.cast_one];nlinarith
  have hf := Real.exp_le_exp.mpr (show (6:ℝ)*n ≤ 6*z by linarith)
  have hg := split (w:=7*z) (exp_ge (show (1:ℝ) ≤ z by linarith)) hf
    (by linarith) (by linarith)
  exact (times (by positivity)
    (times (by positivity) hg (Real.exp_le_exp.mpr hc)) ht).trans_eq (by congr 1;ring)



theorem resolve_bound (hr : 0 ≤ 4*τ/R) (hr' : 4*τ/R ≤ Real.exp (-s))
    (he : 0 ≤ 4*ε) (he' : 4*ε ≤ Real.exp (-s))
    (hs : 0 < s) (hx : 4*x ≤ (n:ℝ)*s)
    (hc : C ≤ z) (hn : (n:ℝ) ≤ z) (hz : 8 ≤ z) :
    resolution n C τ R ε ≤ Real.exp (15*z-4*x) := by
  have hf := Real.exp_le_exp.mpr (show (6:ℝ)*n ≤ 6*z by linarith)
  exact split (loss_bound hr hr' hs hx hc hn hz)
    (times (by positivity) hf (loss_bound he he' hs hx hc hn hz)) (by linarith) (by linarith)

theorem miss_bound {F U : ℝ} (hf : 0 ≤ F)
    (hf' : F ≤ Real.exp (-(2*x))) (hu : U ≤ Real.exp (15*z-4*x))
    (hc : C ≤ z) (hz : 8 ≤ z) (hz' : 1000*z ≤ x) :
    F*Real.exp C + (4+F)*U ≤ Real.exp (2*z-2*x) := by
  have hx : 0 < x := by linarith
  have hd : F ≤ 1 := hf'.trans (Real.exp_le_one_iff.mpr (by linarith))
  have he : 4+F ≤ Real.exp z := exp_ge (by linarith)
  exact split (times hf hf' (Real.exp_le_exp.mpr hc)) (times (by positivity) he hu)
    (by linarith) (by linarith)



open Cube.Choice
theorem budgets (w : Range H n M b j 1 t h x y z)
    (hw : K.h.val = Cube.Choice.step H n (Real.exp y))
    (hA : 0 ≤ A) (hA' : A ≤ Real.exp z)
    (hr : 0 ≤ 4*τ/R) (hr' : 4*τ/R ≤ Real.exp (-s))
    (he : 0 ≤ 4*ε) (he' : 4*ε ≤ Real.exp (-s))
    (hs : 0 < s) (hx : 4*x ≤ (n:ℝ)*s) (hc : C ≤ z) :
    A*labor K t C ≤ Real.exp (31*z) ∧
    A*miss K t R ε (radius H) (width H n) C ≤ h*Real.exp (31*z) := by
  have hz : 8 ≤ z := by linarith [w.middle,w.large]
  have hv := price_nonneg H n zero_le_one w.hop (Real.exp_pos y)
  have hv' := w.price_bound
  have hf := loss_nonneg H n zero_le_one w.hop (Real.exp_pos y)
  have hf' := w.loss_bound
  simp only [Cube.Choice.price,Cube.Choice.loss,one_mul] at hv hv' hf hf'
  rw [labor,miss,hw]
  constructor
  · exact (times hA hA' (labor_bound hv hv' hc w.depth hz)).trans_eq (by congr 1;ring)
  have hu := resolve_bound hr hr' he he' hs hx hc w.depth hz
  apply (times hA hA' (miss_bound hf hf' hu hc hz w.room)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right w.lo (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp];linarith


end Bounds
end Signal
end Record
end Hubbard.Electron

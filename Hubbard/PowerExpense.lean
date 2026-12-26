module

public import Hubbard.ExponentialCaps

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}

theorem Huge.stage (hx : Huge x) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hK : Cap x K (1/10000)) (hC : Cap x C (1/10000)) (hW : Cap x W (1/10000))
    (hN : Bulk x k N (98/100+a)) (hA : Bulk x k A (98/100-a)) :
    Bulk x k (stageCost K C (powR x (-a)) W N A) (99/100) := by
  have h₂ := (hx.num (y:=2) (by norm_num) (by norm_num)).mul hC
  have h₁ := hK.add h₂ hx (c:=2/10000) (by norm_num) (by norm_num)
  have h₃ := hN.left (h₁.mul (generated x (-a))) hk
  have hi : Cap x ((powR x (-a))⁻¹) a := by
    rw [powR_neg,inv_inv]
    exact generated x a
  have h₄ : Bulk x k (A / powR x (-a)) (98/100-a+a) := by
    rw [div_eq_mul_inv]
    exact hA.mul hi hk
  have hone : Cap x 1 0 := by simp [Cap]
  have h₅ := (hA.left (hW.pow 2) hk).left (h₂.mul (hi.add hone hx le_rfl ha)) hk
  have h₆ := h₃.add h₄ hx hk (c:=981/1000) (by linarith) (by linarith)
  exact (h₆.add h₅ hx hk (c:=982/1000) (by norm_num) (by push_cast;linarith)).relax
    hx.nn hk (by norm_num)

theorem Huge.penalty (hx : Huge x) (hB : Cap x b (1/10000)) (hH : Cap x u (1/10000)) :
    Cap x (IMS.Frame.penalty b u) (2/1000) := by
  have h₄ := hx.num (y:=4) (by norm_num) (by norm_num)
  have h₁ := (hx.num (y:=8192) (by norm_num) (by norm_num)).mul
    (((h₄.mul hB).mul (hH.pow 2)).pow 2)
  have h₂ := (hx.num (y:=4096) (by norm_num) (by norm_num)).mul ((h₄.mul (hH.pow 2)).pow 2)
  have h₃ := (hx.num (y:=512) (by norm_num) (by norm_num)).add h₁ hx
    (c:=1/1000) (by norm_num) (by norm_num)
  exact (h₃.add h₂ hx (c:=12/10000) (by norm_num) (by norm_num)).relax hx.nn (by norm_num)

theorem Huge.charge (hx : Huge x) (hk : 0 ≤ k) (ha : a ≤ 105/100)
    (hB : Cap x b (1/10000)) (hH : Cap x u (1/10000)) (hS : Bulk x k y (2001/1000))
    (hd : Cap x d (-106/100)) (hr : Bulk x k z (813/1000-a)) :
    Bulk x k (16384*d^2*y + IMS.Frame.penalty b u*z) (98/100-a) := by
  have hs := hS.left ((hx.num (y:=16384) (by norm_num) (by norm_num)).mul (hd.pow 2)) hk
  have hp := hr.left (hx.penalty hB hH) hk
  exact (hs.add hp hx hk (c:=97/100-a) (by push_cast;linarith) (by linarith)).relax hx.nn hk
    (by linarith)

end Hubbard.Cascade

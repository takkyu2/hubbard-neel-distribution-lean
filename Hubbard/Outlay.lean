module

public import Hubbard.Forecast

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


variable (w : Range H n M b j 1 t h x y z)
include w

def count (M j b : ℕ) := M*(2*j+1)^2*b+1

theorem many : (count M j b:ℝ) ≤ Real.exp (5*z) := by
  rw [count]
  push_cast
  have hz : 1280 ≤ z := w.large.trans w.middle
  have hs : (M:ℝ) ≤ Real.exp y := by linarith [w.sites,Nat.cast_nonneg (α:=ℝ) M]
  have ht := power (by positivity) w.near 2
  push_cast at ht
  exact split (times (by positivity) (times (by positivity) hs ht) w.overlap)
    (exp_ge (show (1:ℝ) ≤ z by linarith)) (by linarith [w.middle]) (by linarith)

theorem small :
    16*((count M j b:ℝ)*h*Real.exp (31*z)) ≤ 1 := by
  have hz : 1280 ≤ z := w.large.trans w.middle
  have hs : 16 ≤ Real.exp z := exp_ge (by linarith)
  have hh := w.strength
  apply (times (by norm_num) hs (times (by positivity)
    (times (by positivity) (many w) w.hi) le_rfl)).trans
  rw [Real.exp_le_one_iff]
  linarith [w.room]

theorem factor :
    4096*(count M j b:ℝ)*Real.exp (31*z)^2 ≤ Real.exp (71*z) := by
  have hz : 1280 ≤ z := w.large.trans w.middle
  have hd : 4096 ≤ Real.exp (4*z) := exp_ge (by linarith)
  have he := power (Real.exp_pos (31*z)).le le_rfl 2
  exact (times (by positivity) (times (by norm_num) hd (many w)) he).trans_eq (by
    push_cast;congr 1;ring)

theorem tail : 1 ≤ h*8^j := by
  have ht : Real.exp (3*x) ≤ 8^j := by
    apply (Real.exp_le_exp.mpr w.far).trans
    rw [show (j:ℝ) = (j:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
  apply le_trans _ (mul_le_mul w.lo ht (Real.exp_pos _).le w.strength.le)
  rw [← Real.exp_add]; apply Real.one_le_exp; linarith [w.x_pos]



theorem form {L : ℕ} (he : Even (L+3))
    (hw : K.h.val = Cube.Choice.step H n (Real.exp y))
    (hA : 0 ≤ A) (hA' : A ≤ Real.exp z)
    (hr' : 4*τ/R ≤ Real.exp (-s)) (he' : 4*ε ≤ Real.exp (-s))
    (hs : 0 < s) (hx : 4*x ≤ (n:ℝ)*s) (hc : cap K t T η ξ M ≤ z)
    (hset : Setting K k t T R ε η (Cube.Choice.radius H) (Cube.Choice.width H n))
    (ht : 12*τ ≤ T)
    {ψ : Ket (Site L)} (hg : Ground (squareBox he) (spinOrder _) t 1 ψ)
    {I : Type} [Fintype I] (Z : I → Finset (Site L)) (V : I → Operator (Site L))
    (hv : ∀ i, Family (squareBox he) (Z i) k H (η*ε*(τ*1/2)) ξ A (V i))
    (hp : ∀ u, (Cube.labels Z u).card ≤ b) (hm : ∀ i, (Z i).card ≤ M)
    {φ : Ket (Site L)} (hf : Half (spinOrder _) φ) (hn : mass φ = 1) :
    h * |(ev φ (Complex.I • ∑ i, V i)).re| ≤
      Fintype.card I*h^2*Real.exp (71*z) + 8*τ *
        (energy (squareBox he) (spinOrder _) t 1 φ - energy (squareBox he) (spinOrder _) t 1 ψ) := by
  have ha := K.hp
  have hr : 0 < R := lt_trans (by positivity) hset.scale.ha
  have hi := hset.scale.he
  obtain ⟨hb,hd⟩ := budgets w hw hA hA' (by positivity) hr' (by positivity) he' hs hx hc
  have hN : M*(2*j+1)^2*b < count M j b := Nat.lt_add_one _
  have hN' : (1:ℝ) ≤ count M j b := by exact_mod_cast (Nat.zero_le _).trans_lt hN
  have hW : 1 ≤ Real.exp (31*z) := Real.one_le_exp (by linarith [w.z_pos])
  have hh := w.strength
  have hq := transfer hg hf hn hm hp hN hset ht hh hW (tail w) (small w) hb
    (hd.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hh.le hN') (Real.exp_pos _).le)) hv
  refine hq.trans (add_le_add ?_ le_rfl)
  rw [mul_assoc (Fintype.card I:ℝ) (h^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (factor w) (sq_nonneg _))
    (Nat.cast_nonneg _)


end Bounds
end Signal
end Record
end Hubbard.Electron

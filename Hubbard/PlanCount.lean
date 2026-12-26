module

public import Hubbard.BookBounds

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}

set_option maxRecDepth 4096

def bits (A : Stage) := A.highBook.card + A.F.card + 3*A.rank + 15

theorem binary_count (A : Stage) : ticketLimit A ≤ 2^bits A := by
  have hh : 0 < A.D := A.D_pos
  have e₁ : 16*A.D+1 ≤ 2^(A.rank+5) := by
    rw [pow_add,show (2:ℕ)^5 = 32 by decide]
    change _ ≤ A.D*32
    omega
  have e₂ : A.D+1 ≤ 2^(A.rank+1) := by
    rw [pow_succ]
    change _ ≤ A.D*2
    omega
  let k := A.highBook.card + (A.F.card + (3+(A.rank+5)*2+(A.rank+1)))
  have h₀ : 0 < (2:ℕ)^k := by positivity
  rw [show bits A = k+1 by unfold bits k;omega,pow_succ]
  refine le_trans ?_ (show 2^k+1 ≤ (2:ℕ)^k*2 by omega)
  unfold ticketLimit k
  rw [pow_add,pow_add,pow_add,pow_add, pow_mul]
  have e₃ : A.F.card ≤ 2^A.F.card := Nat.lt_two_pow_self.le
  have e₄ : 6 ≤ (2:ℕ)^3 := by decide
  gcongr

theorem ticket_cost (A : Stage) : (ticketLimit A:ℝ) ≤ exp (bits A) := by
  apply ((Nat.cast_le (α:=ℝ)).mpr (binary_count A)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← mul_one (bits A:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (1:ℝ)]) _

theorem bits_rate (Q : Design) :
    ∀ᶠ r : ℕ in atTop, ∀ H, (bits (Q.stage H r):ℝ) ≤ powR (logEdge r) (8/10) := by
  filter_upwards [tall,exp_factor (4120+Q.F.card) (by norm_num : (0:ℝ) < 68/100)] with r hr hc
  intro H
  have hp : 1 ≤ powR (logEdge r) (12/100) := one_le_exp_iff.mpr
    (mul_nonneg (by norm_num) (logEdge_nn _))
  have hh := mul_le_mul_of_nonneg_right hc (Cascade.pos (logEdge r) (12/100)).le
  rw [← powR_add,show (68:ℝ)/100+12/100=8/10 by norm_num] at hh
  rw [bits]
  push_cast
  change ((Q.stage H r).highBook.card:ℝ) + Q.F.card + 3*r + 15 ≤ _
  have he : 0 ≤ (Q.F.card:ℝ)*r := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hp (show 0 ≤ (24+(Q.F.card:ℝ))*((r:ℝ)+1) by positivity)
  linarith only [hh,high_book hr Q H,h₁,he,Nat.cast_nonneg (α:=ℝ) r]

theorem choices (Q : Design) :
    ∀ᶠ r : ℕ in atTop, ∀ H, ChoiceBound (Q.stage H r) := by
  filter_upwards [bits_rate Q,exponential_const (2*Q.F.card) (by norm_num : (0:ℝ) < 8/10)]
    with r hb hc
  intro H
  refine ⟨?_,(ticket_cost _).trans (exp_le_exp.mpr (hb H))⟩
  have he := (Nat.cast_le (α:=ℝ)).mpr (palette_card (Q.stage H r))
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  exact (he.trans hc).trans (by
    change powR (logEdge r) (8/10) ≤ exp (powR (logEdge r) (8/10))
    linarith only [add_one_le_exp (powR (logEdge r) (8/10))])

end Hubbard.Compass.Scaling

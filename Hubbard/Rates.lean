module

public import Hubbard.PolynomialForm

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

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]

namespace Rates
open Choice

/-- x is the logarithm of length. y controls polynomial factors. The slack z can
be chosen o(x). This range is expressed by inequalities between real numbers. -/
structure Range (H n M b j : ℕ) (A t h x y z : ℝ) : Prop where
  large : 1280 ≤ y
  middle : y ≤ z
  room : 1000*z ≤ x
  sites : 2*(M+1:ℝ) ≤ Real.exp y
  overlap : (b:ℝ) ≤ Real.exp y
  near : 2*(j:ℝ)+1 ≤ Real.exp y
  far : 3*x ≤ j
  slots : (H:ℝ)+1 ≤ Real.exp y
  powers : (H:ℝ)*y^3 ≤ z
  tests : (n:ℝ)+1 ≤ Real.exp y
  depth : (n:ℝ) ≤ z
  accuracy : 4*x ≤ n*y
  pos : 0 ≤ A
  size : A ≤ Real.exp z
  lower : Real.exp (-(y^3)) ≤ t
  upper : t ≤ 1
  lo : Real.exp (-(2*x)) ≤ h
  hi : h ≤ Real.exp (-(x/25))

variable {H n M b j : ℕ} {A t h x y z : ℝ}

theorem power {a v : ℝ} (ha : 0 ≤ a) (hv : a ≤ Real.exp v) (p : ℕ) :
    a^p ≤ Real.exp (p*v) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ ha hv _

theorem times {a v b w : ℝ} (ha : 0 ≤ a)
    (hu : a ≤ Real.exp v) (hv : b ≤ Real.exp w) : a*b ≤ Real.exp (v+w) := by
  rw [Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hv ha).trans
    (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)

theorem exp_ge {a b : ℝ} (h : a ≤ b) : a ≤ Real.exp b :=
  (h.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

namespace Range
variable (p : Range H n M b j A t h x y z)
include p

theorem x_pos : 0 < x := by linarith [p.large,p.middle,p.room]
theorem y_pos : 0 < y := by linarith [p.large]
theorem z_pos : 0 < z := p.y_pos.trans_le p.middle
theorem hop : 0 < t := (Real.exp_pos _).trans_le p.lower
theorem strength : 0 < h := (Real.exp_pos _).trans_le p.lo
theorem cubic : y ≤ y^3 := by
  have hy : 1 ≤ y := by linarith [p.large]
  exact le_self_pow₀ hy (by decide)
theorem leading : 1280 ≤ Real.exp y := exp_ge p.large

theorem t_inv : 1/t ≤ Real.exp (y^3) := by
  rw [← neg_neg (y^3),Real.exp_neg]
  exact one_div_le_one_div_of_le (by positivity) p.lower |>.trans_eq (one_div _)

theorem step_inv : (Choice.step H n (Real.exp y))⁻¹ ≤ Real.exp (4*y) := by
  have he : (Choice.step H n (Real.exp y))⁻¹ =
      1280*(H+1:ℝ)*(n+1:ℝ)*Real.exp y := by
    unfold Choice.step Choice.width Choice.radius
    field_simp
    ring
  rw [he]
  refine (times (by positivity)
    (times (by positivity) (times (by norm_num) p.leading p.slots) p.tests)
    (le_refl (Real.exp y))).trans_eq ?_
  congr 1
  ring

theorem overhead_four : (4:ℝ)^H ≤ Real.exp z := by
  exact (power (a:=4) (by norm_num) (exp_ge (b:=y^3) (by linarith [p.large,p.cubic])) H).trans
    (Real.exp_le_exp.mpr p.powers)

theorem overhead_hop : (4/t)^H ≤ Real.exp (2*z) := by
  have ht : 4/t ≤ Real.exp (y^3+y^3) := by
    rw [← mul_one_div 4]
    exact times (by norm_num) (exp_ge (by linarith [p.cubic,p.large])) p.t_inv
  have hpos := p.hop
  exact (power (by positivity) ht H).trans (Real.exp_le_exp.mpr (by linarith [p.powers]))

theorem overhead_mesh {v : ℝ} (hv : 0 < v) (hle : Choice.step H n (Real.exp y) ≤ v) :
    v⁻¹^(2*H) ≤ Real.exp (8*z) := by
  have hs := step_pos H n (Real.exp_pos y)
  have h : v⁻¹ ≤ Real.exp (4*y) := by
    apply le_trans _ p.step_inv
    exact inv_anti₀ hs hle
  apply (power (by positivity) h _).trans
  rw [Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  linarith [p.powers,mul_le_mul_of_nonneg_left p.cubic (Nat.cast_nonneg H)]

theorem overhead_n : (2:ℝ)^n ≤ Real.exp z := by
  apply (power (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) n).trans
  rw [Real.exp_le_exp,mul_one]
  exact p.depth

theorem price_bound : Choice.price H n A t (Real.exp y) ≤ Real.exp (14*z) := by
  have ht := p.hop
  have hm := p.overhead_mesh (step_pos H n (Real.exp_pos y)) le_rfl
  have hh := times (by positivity) (times (by positivity) p.overhead_n
    (times (by positivity) p.overhead_hop p.overhead_four)) hm
  rw [show z+(2*z+z)+8*z = 12*z by ring] at hh
  have he : overhead H n t (Choice.step H n (Real.exp y)) ≤ Real.exp (z+12*z) := by
    unfold overhead
    rw [div_eq_mul_inv,← inv_pow]
    apply (add_le_add le_rfl hh).trans
    have hc : 3 ≤ Real.exp z := exp_ge (by linarith [p.large,p.middle])
    have hd : 1 ≤ Real.exp (12*z) := Real.one_le_exp (by linarith [p.z_pos])
    rw [Real.exp_add]
    nlinarith
  exact (times p.pos p.size he).trans_eq (by congr 1; ring)

theorem loss_bound : Choice.loss H n A t (Real.exp y) ≤ Real.exp (-(2*x)) := by
  have he : 1 ≤ Real.exp y := Real.one_le_exp p.y_pos.le
  have ht := p.hop
  have hw := width_pos H n
  have hw' : width H n ≤ radius H := by
    exact div_le_self (Choice.pos H).le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hm := p.overhead_mesh (Choice.pos H) ((step_lt H n he).le.trans hw')
  have hn : (2:ℝ)^(2*H) ≤ Real.exp z := by
    rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact p.overhead_four
  have hd : (Real.exp y)⁻¹^n ≤ Real.exp (-(4*x)) := by
    rw [← Real.exp_neg,← Real.exp_nat_mul,Real.exp_le_exp]
    linarith [p.accuracy]
  unfold Choice.loss remainder
  rw [Choice.ratio,div_eq_mul_inv _ ((radius H)^(2*H)),← inv_pow]
  have hr := Choice.pos H
  apply (times p.pos p.size (times (by positivity)
    (times (by positivity) (times (by positivity)
      (times (by positivity) p.overhead_hop p.overhead_four) hn) hm) hd)).trans
  rw [Real.exp_le_exp]
  linarith [p.room,p.z_pos]

theorem tail_bound : 4*Choice.price H n A t (Real.exp y) ≤ h*8^j := by
  have hd : 4 ≤ Real.exp z := exp_ge (by linarith [p.large,p.middle])
  have ht : Real.exp (3*x) ≤ 8^j := by
    apply (Real.exp_le_exp.mpr p.far).trans
    rw [show (j:ℝ) = (j:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  apply (times (by norm_num) hd p.price_bound).trans
  apply le_trans _ (mul_le_mul p.lo ht (Real.exp_pos _).le p.strength.le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [p.room,p.z_pos]

theorem site_bound :
    6*(h*Choice.price H n A t (Real.exp y)*b)*(M+1)*(((2*j+1:ℕ)^2:ℕ):ℝ) ≤ 1 := by
  have hw := price_nonneg H n p.pos p.hop (Real.exp_pos y)
  have hh := p.strength
  have hm : (M:ℝ)+1 ≤ Real.exp y := by linarith [p.sites,Nat.cast_nonneg (α:=ℝ) M]
  have hs : 6 ≤ Real.exp y := exp_ge (by linarith [p.large])
  have hf : (((2*j+1:ℕ)^2:ℕ):ℝ) ≤ Real.exp (2*y) := by
    push_cast
    simpa only [Nat.cast_ofNat] using power (by positivity) p.near 2
  apply (times (by positivity) (times (by positivity) (times (by norm_num) hs
    (times (by positivity) (times hh.le p.hi p.price_bound) p.overlap)) hm) hf).trans
  rw [Real.exp_le_one_iff]
  linarith [p.room,p.middle,p.z_pos]

theorem allows : Allows H n M b j A t h (Real.exp y) :=
  ⟨p.pos,p.hop,p.upper,p.sites,p.strength.le,p.loss_bound.trans p.lo,p.tail_bound,p.site_bound⟩

theorem fee_bound : fee M b (Choice.price H n A t (Real.exp y)) ≤ Real.exp (31*z) := by
  have hw := price_nonneg H n p.pos p.hop (Real.exp_pos y)
  have hm : (M:ℝ)+1 ≤ Real.exp z := by
    have hp := (Real.exp_le_exp.mpr p.middle)
    linarith [p.sites,Nat.cast_nonneg (α:=ℝ) M]
  have hb := p.overlap.trans (Real.exp_le_exp.mpr p.middle)
  have ha : Choice.price H n A t (Real.exp y)^2*(b:ℝ)*(M+1) ≤ Real.exp (30*z) := by
    apply (times (by positivity) (times (by positivity) (power hw p.price_bound 2) hb) hm).trans_eq
    push_cast
    congr 1
    ring
  have hl : 38 ≤ Real.exp z := exp_ge (by linarith [p.large,p.middle])
  have hk : 1 ≤ Real.exp (30*z) := Real.one_le_exp (by linarith [p.z_pos])
  rw [show 31*z = z+30*z by ring,Real.exp_add]
  unfold fee
  linarith only [ha,mul_le_mul_of_nonneg_right hl ((by norm_num : (0:ℝ) ≤ 1).trans hk),hk]

theorem form {L : ℕ} (he : Even (L+3))
    {ψ : Ket (Site L)} (hg : Ground (squareBox he) (spinOrder _) t 1 ψ)
    (T : I → Finset (Site L)) (Z : I → Operator (Site L))
    (hz : ∀ i, FamilyCost (squareBox he) (T i) H A (Z i))
    (hb : ∀ u, (labels T u).card ≤ b) (hm : ∀ i, (T i).card ≤ M)
    {φ : Ket (Site L)} (hf : Half (spinOrder _) φ) (hn : mass φ = 1) :
    h * |(ev φ (Complex.I • ∑ i, Z i)).re| ≤
      (Fintype.card I)*h^2*Real.exp (31*z) +
        (1/(640*Real.exp y)) *
        (energy (squareBox he) (spinOrder _) t 1 φ - energy (squareBox he) (spinOrder _) t 1 ψ) :=
  (polynomial_form he p.allows hg T Z hz hb hm hf hn).trans
    (add_le_add (mul_le_mul_of_nonneg_left p.fee_bound (by positivity)) le_rfl)

end Range
end Rates
end Cube
end Record
end Hubbard.Electron

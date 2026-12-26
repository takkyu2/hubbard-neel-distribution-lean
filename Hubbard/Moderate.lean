module

public import Hubbard.Rates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
open Asymptotics

/-- A short path and a real polynomial in additional diagonal spins.
The exponent α may be any number strictly below one. -/
structure Window (H M b : ℕ) (A t h x p α δ : ℝ) : Prop where
  sites : 2*(M+1:ℝ) ≤ x^p
  overlap : (b:ℝ) ≤ x^p
  length : (H:ℝ) ≤ x^α
  pos : 0 ≤ A
  size : A ≤ Real.exp (δ*x)
  lower : Real.exp (-(Real.log x)^3) ≤ t
  upper : t ≤ 1
  lo : Real.exp (-(2*x)) ≤ h
  hi : h ≤ Real.exp (-(x/25))

variable {H n M b j : ℕ} {A t h x y z p α δ : ℝ}

def depth (x y : ℝ) := ⌈4*x/y⌉₊
def cutoff (x : ℝ) := ⌈3*x⌉₊

theorem from_window (hx : 10 ≤ x) (hp : 2 ≤ p) (ha : α < 1)
    (hu : 1280 ≤ p*Real.log x) (hz : p*Real.log x ≤ δ*x)
    (hd : δ ≤ 1/1000)
    (hn : 4*x/(p*Real.log x)+1 ≤ δ*x)
    (hk : x^α*(p*Real.log x)^3 ≤ δ*x)
    (w : Window H M b A t h x p α δ) :
    Range H (depth x (p*Real.log x)) M b (cutoff x) A t h x (p*Real.log x) (δ*x) := by
  have hx' : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl := Real.log_nonneg hx1
  have hq : 0 < p*Real.log x := by linarith
  have he : Real.exp (p*Real.log x) = x^p := by rw [mul_comm,Real.exp_mul,Real.exp_log hx']
  have hm : 6*x+3 ≤ Real.exp (p*Real.log x) := by
    rw [he]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hx1 hp)
    rw [Real.rpow_two]
    nlinarith
  have hu' : 4*x/(p*Real.log x) ≤ x := by
    rw [div_le_iff₀ hq]
    nlinarith
  have hv : (depth x (p*Real.log x):ℝ) < 4*x/(p*Real.log x)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hj : (cutoff x:ℝ) < 3*x+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨hu,hz,?_,he.symm ▸ w.sites,he.symm ▸ w.overlap,?_,Nat.le_ceil _,?_,?_,?_,
    hv.le.trans hn,?_,w.pos,w.size,?_,w.upper,w.lo,w.hi⟩
  · nlinarith
  · linarith
  · have hh : (H:ℝ) ≤ x := w.length.trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 ha.le).trans_eq (Real.rpow_one _))
    linarith
  · exact (mul_le_mul_of_nonneg_right w.length (by positivity)).trans hk
  · linarith
  · exact (div_le_iff₀ hq).mp (Nat.le_ceil _)
  apply le_trans _ w.lower
  rw [Real.exp_le_exp,neg_le_neg_iff]
  gcongr
  nlinarith

theorem power_eventually (hp : 2 ≤ p) (ha : α < 1) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, x^α * (p*Real.log x)^3 ≤ δ*x := by
  have hp' : 0 < p := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (↑(3:ℕ)) (sub_pos.mpr ha)).def
    (div_pos hd (pow_pos hp' 3))
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with x hx h1
  have h0 : 0 < x := by linarith
  have hl := Real.log_pos h1
  simp only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (pow_pos hl _),
    abs_of_pos (Real.rpow_pos_of_pos h0 _)] at hx
  have hpw := mul_le_mul_of_nonneg_left hx (show 0 ≤ x^α*p^3 by positivity)
  rw [mul_pow,← mul_assoc]
  apply hpw.trans_eq
  have hs : x^α * x^(1-α) = x := by rw [← Real.rpow_add h0,add_sub_cancel,Real.rpow_one]
  calc
    _ = δ*(x^α*x^(1-α)) := by field_simp
    _ = _ := by rw [hs]

theorem count_eventually (hp : 2 ≤ p) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, 4*x/(p*Real.log x)+1 ≤ δ*x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4/δ)),
    eventually_ge_atTop (2/δ)] with x h h'
  have hx := (div_pos (by norm_num : (0:ℝ) < 2) hd).trans_le h'
  have hl := (div_pos (by norm_num : (0:ℝ) < 4) hd).trans_le h
  have hp' : 0 < p := by linarith
  rw [div_le_iff₀ hd] at h h'
  have hu : 4*x/(p*Real.log x) ≤ δ*x/2 := by
    rw [div_le_iff₀ (by positivity)]
    have hi : 8 ≤ p*(Real.log x*δ) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hi hx.le]
  linarith

theorem eventually_range (hp : 2 ≤ p) (ha : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {H M b : ℕ} {A t h : ℝ}, Window H M b A t h x p α δ →
      Range H (depth x (p*Real.log x)) M b (cutoff x) A t h x (p*Real.log x) (δ*x) := by
  have hr := (Real.isLittleO_log_id_atTop.const_mul_left p).def hd
  filter_upwards [power_eventually hp ha hd,count_eventually hp hd,hr,
    eventually_ge_atTop (10:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1280)] with x hk hn hz hx hl
  have hu : 1280 ≤ p*Real.log x := by nlinarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (by linarith : 0 ≤ x),
    abs_of_nonneg (by linarith : 0 ≤ p*Real.log x)] at hz
  exact fun {_ _ _ _ _ _} => from_window hx hp ha hu hz hd' hn hk

theorem energy_units (G : Lattice X) (o : Ordering X) (t : ℝ) {u : ℝ} (hu : 0 < u) (v : Ket X) :
    energy G o (t/u) 1 v = energy G o t u v / u := by
  have he : Electron.H G o (t/u) 1 = u⁻¹ • Electron.H G o t u := by
    have hn := Complex.ofReal_ne_zero.mpr hu.ne'
    rw [← Complex.coe_smul,Electron.H,Electron.H,smul_add,smul_smul,smul_smul,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_inv,inv_mul_cancel₀ hn,
      mul_neg,mul_comm (u:ℂ)⁻¹,div_eq_mul_inv]
  rw [energy,he,scale_eval,energy,div_eq_inv_mul]

theorem normalize {G : Lattice X} {o : Ordering X} {u : ℝ} {ψ : Ket X} (hu : 0 < u)
    (hg : Ground G o t u ψ) : Ground G o (t/u) 1 ψ := by
  refine ⟨hg.1,hg.2.1,fun φ hn hf => ?_⟩
  rw [energy_units _ _ _ hu,energy_units _ _ _ hu]
  exact div_le_div_of_nonneg_right (hg.2.2 φ hn hf) hu.le

/-- Quantitative subpower loss for finite polynomial current families. The lower
cutoff on t/u is the first of the two regimes in the square-lattice comparison. -/
theorem moderate (hp : 2 ≤ p) (ha : α < 1) (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L H M b : ℕ} {A t u h : ℝ} (he : Even (L+3)),
      0 < u → Window H M b A (t/u) h x p α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ {J : Type} [Fintype J] (T : J → Finset (Site L)) (Z : J → Operator (Site L)),
      (∀ i, FamilyCost (squareBox he) (T i) H A (Z i)) →
      (∀ y, (labels T y).card ≤ b) → (∀ i, (T i).card ≤ M) →
      ∀ {φ : Ket (Site L)}, Half (spinOrder _) φ → mass φ = 1 →
      h * |(ev φ (Complex.I • ∑ i, Z i)).re| ≤
        (Fintype.card J)*h^2*Real.exp (31*δ*x) +
        (energy (squareBox he) (spinOrder _) t u φ - energy (squareBox he) (spinOrder _) t u ψ)
          / (640*x^p*u) := by
  filter_upwards [eventually_range hp ha hd hd',eventually_gt_atTop (0:ℝ)] with x hR hx
  intro L H M b A t u h he hu hw ψ hg J _ T Z hz hb hm φ hf hn
  have ht := (hR hw).form he (normalize hu hg) T Z hz hb hm hf hn
  rw [energy_units _ _ _ hu,energy_units _ _ _ hu,
    show Real.exp (p*Real.log x) = x^p by rw [mul_comm,Real.exp_mul,Real.exp_log hx],
    ← mul_assoc 31] at ht
  apply ht.trans_eq
  ring

end Rates
end Cube
end Record
end Hubbard.Electron

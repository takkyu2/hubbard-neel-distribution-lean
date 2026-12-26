module

public import Hubbard.ScreenedReference
public import XXZ.Gaussian

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Charge Electron.Exchange Transverse
namespace LocalTurn
variable {L : ℕ} (he : Even (L+3))
local notation "Γ" => squareBox he
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ψ : Ket (Site L)} {p r : ℝ} {C S : Finset (Bond L)}

open XY.Square
variable {φ : Wave (Site L)} {h : Site L → ℝ} {c : ℝ}

def zmean (φ : Wave Y) (i : Y) := Torus.sign i * Mirror.qz φ i

theorem gauge_mean (hn : mass φ = 1) (i : Y) : Mirror.qz (Torus.switch φ) i = Mirror.qz φ i := by
  rw [Mirror.qz_eq ((Torus.switch_mass _).trans hn),Torus.switch_pair,Torus.sign_sq,one_mul,
    Mirror.qz_eq hn]

theorem gradient (hn : mass φ = 1) :
    dirichlet Γ (zmean φ) ≤ 2 * Mirror.total (Mirror.fee (1/2) 1) (Torus.switch φ) := by
  rw [dirichlet,Fintype.sum_prod_type,Finset.sum_comm,Mirror.total,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let j := i + project L (step b)
  change (zmean φ i - zmean φ j)^2 ≤ 2 * Mirror.fee (1/2) 1 (Torus.switch φ) i j
  rw [zmean,zmean,show Torus.sign j = -Torus.sign i from Torus.sign_step he i b,
    neg_mul,sub_neg_eq_add,← mul_add,mul_pow,pow_two (Torus.sign i),Torus.sign_sq,
    one_mul,Mirror.fee,gauge_mean hn,gauge_mean hn]
  linarith only [sq_nonneg (Mirror.px (Torus.switch φ) i - Mirror.px (Torus.switch φ) j)]

theorem gradient_excess (hn : mass φ = 1) :
    dirichlet Γ (zmean φ) ≤ 2 * (Torus.heisForm φ - XY.volume L * Torus.heisMinimum L) := by
  have hg := Mirror.gaussian (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1) he
    ((Torus.switch_mass _).trans hn)
  rw [mul_one] at hg
  have hh := gradient he hn
  rw [Torus.box_gauge he,hn,(Torus.heis_ground he).choose_spec.2.2]
  linarith only [hh,hg]

theorem all_exchange :
    ∑ e : Bond L, exchange2 e.1 (tip Γ e) =
      (Fintype.card (Bond L):ℂ) • 1 - (4:ℂ) • Torus.heis L := by
  simp only [exchange2_spin,Finset.sum_sub_distrib,← Finset.smul_sum,Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  rw [Fintype.sum_prod_type]
  rfl

def staggerField (h : Y → ℝ) (i : Y) := Torus.sign i * h i / 2

theorem spin_field_value (h : Y → ℝ) (φ : Wave Y) :
    (ev φ (∑ i, (staggerField h i:ℂ) • fieldZ i)).re = ∑ i, h i * zmean φ i := by
  rw [ev_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fieldZ_spin,ev_smul,ev_smul,Complex.re_ofReal_mul,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    Complex.re_ofReal_mul,staggerField,zmean,Mirror.qz]
  ring

theorem spin_value (h : Y → ℝ) (hn : mass φ = 1) :
    (ev φ (spinBox he Finset.univ 1 (staggerField h))).re =
      (∑ i, h i * zmean φ i) + Fintype.card (Bond L) - 4*Torus.heisForm φ := by
  rw [spinBox,one_pow,Complex.ofReal_one,one_smul,all_exchange,ev_add,Complex.add_re,
    spin_field_value,ev_sub,ev_smul,ev_smul,ev_one,hn,Complex.ofReal_one,mul_one,Complex.sub_re,
    Complex.natCast_re,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.re_ofReal_mul,
    Torus.heisForm]
  ring

def Budget (h : Y → ℝ) (c : ℝ) :=
  ∀ z : Y → ℝ, (∑ i, h i * z i) ≤ c + 2 * dirichlet Γ z

theorem ref_gaussian (hb : Budget he h c) : refExcess he (staggerField h) 0 ≤ c := by
  obtain ⟨φ,hn,hp⟩ := (highest_best (spinBox_adj he Finset.univ 1 (staggerField h))).attained
  obtain ⟨ξ,hξ,hg,_⟩ := Torus.heis_ground he
  have hl := (highest_best (spinBox_adj he Finset.univ 1 0)).test hξ
  have hz := spin_value he 0 hξ
  have hh : staggerField (0 : Y → ℝ) = 0 := by funext i;simp [staggerField]
  rw [hh] at hz
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add] at hz
  rw [div_eq_iff (volume_pos _).ne'] at hg
  rw [refExcess,← hp,spin_value he h hn]
  linarith only [hb (zmean φ),gradient_excess he hn,hl,hg,hz]

end LocalTurn
end Hubbard

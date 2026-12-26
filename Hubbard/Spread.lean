module

public import Hubbard.Within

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
open Pieces Script
variable {L j m p : ℕ} {he : Even (L+3)}
    {t u e T r b c B C h : ℝ} {D I : Type} [Fintype I] {w : Script D}
    {Z : I → Finset (Site L)} {V : I → Operator (Site L)}

local notation "ω" => spinOrder (Site L)
local notation "Λ" => squareBox he
local notation "Wg" => shiba Λ ω



theorem CurrentOn.commute {o : Ordering X} {S T : Finset X} {P Q : Operator X}
    (hP : CurrentOn o S P) (hQ : CurrentOn o T Q) (hd : Disjoint S T) : Commute P Q :=
  hQ.outward hd.symm hP.inward

structure Tariff (t u T r B C b c h : ℝ) (w : Script D) : Prop where
  small : T * speed t u 1 ≤ 1/2
  time : duration w + duration w/2 ≤ T
  field : 0 ≤ h
  perturb : 2*(h*b)*Real.exp 1 ≤ r
  big : h*b < B
  acc : 2*(h*c) < C
  positive : 0 ≤ r
  radius : 2*r ≤ 1
  price : 0 ≤ B
  slack : 0 ≤ C

theorem spread_order [Fintype D] (hu : 0 ≤ u)
    (hg : (generator Λ t u e).PosSemidef) (hd : Apart Z j)
    (a : Tariff t u T r B C b c h w)
    (hv : ∀ i, Blend he (Z i) t u e T w (V i) b c) :
    h • (Complex.I • ∑ i, V i) ≤
    (Fintype.card I * Flip.price j r (r+B) C) • (1 : Operator (Site L)) +
      duration w • Current.shifted Λ ω t u e := by
  let W := fun i => act Wgᴴ (h • (Complex.I • V i))
  have hg' := shiba_gate Λ ω
  have hw : IsSelfAdjoint (∑ i, W i) := by
    unfold W
    rw [← act_sum,← Finset.smul_sum,← Finset.smul_sum]
    apply Cube.act_self
    change (h • (Complex.I • ∑ i, V i))ᴴ = _
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,
      (fun i => (hv i).valid.skew),star_trivial,Complex.star_def,Complex.conj_I,
      Finset.sum_neg_distrib,neg_smul,smul_neg,neg_neg]
  have hm : ∀ i j, Commute (W i) (W j) := by
    intro i l
    by_cases hil : i = l
    · exact hil ▸ Commute.refl _
    have hc := ((hv i).valid.commute (hv l).valid (hd.disjoint hil))
    have hk := (((hc.smul_left Complex.I).smul_left h).smul_right Complex.I).smul_right h
    change W i * W l = W l * W i
    unfold W
    rw [← hg'.adj.act_mul,← hg'.adj.act_mul,hk.eq]
  have ht := program_order hu hg hw hm hd a.positive a.radius a.price a.slack a.small a.time
    (fun i => (hv i).plan a.field a.perturb a.big a.acc)
  have hi := Cube.act_order ht Wg
  simpa only [W,act_sum,act_add,Cube.undo hg',Cube.act_R,hg'.one,Current.shift_ring,
    Finset.smul_sum] using hi



theorem spread_form [Fintype D] {ψ φ : Ket (Site L)} (hu : 0 < u)
    (hg : Ground Λ ω t u ψ) (hf : Half ω φ) (hn : mass φ = 1) (hd : Apart Z j)
    (a : Tariff t u T r B C b c h w)
    (hv : ∀ i, Blend he (Z i) t u (energy Λ ω t u ψ) T w (V i) b c) :
    h * |(ev φ (Complex.I • ∑ i, V i)).re| ≤
    Fintype.card I * Flip.price j r (r+B) C +
      duration w * (energy Λ ω t u φ - energy Λ ω t u ψ) := by
  let E := energy Λ ω t u ψ
  have hp : (generator Λ t u E).PosSemidef := hg.legs_psd hu
  have h₀ := Cube.measured Λ ω t u E (spread_order hu.le hp hd a hv) hf hn
  have h₁ := Cube.measured Λ ω t u E (spread_order (V:=fun i => -V i)
    hu.le hp hd a (fun i => (hv i).neg)) hf hn
  have ev_neg (A : Operator (Site L)) : ev φ (-A) = -ev φ A := by
    simp only [ev,Matrix.neg_mulVec,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [Finset.sum_neg_distrib,smul_neg,ev_neg,Complex.neg_re,mul_neg] at h₁
  conv_lhs => lhs; rw [← abs_of_nonneg a.field]
  rw [← abs_mul]
  exact abs_le.mpr ⟨neg_le.mp h₁,h₀⟩


end Signal
end Record
end Hubbard.Electron

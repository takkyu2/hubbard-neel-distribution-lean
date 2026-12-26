module

public import Hubbard.PairEstimate

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

open ChargeFlow
variable {L : ℕ} (he : Even (L+3))
local notation "Λ" => squareBox he
variable (ω : Ordering (Site L)) (i : Site L)

open scoped ComplexOrder
variable {he ω} {T r e : ℝ} {D : Finset (Bond L)}
    {B : Operator (Site L)}

variable (he ω) in
def around (B : Operator (Site L))
    (D : Finset (Bond L)) : Prop :=
  ∀ d : Bond L, d ∉ D → Commute (Exchange.transfer ω d.1 (tip Λ d)) B

variable (he ω) in
def edgeDelta (r : ℝ)
    (B : Operator (Site L)) (d : Bond L) :=
  bracket (Exchange.transfer ω d.1 (tip Λ d)) B -
    r • bracket (unperturbed ω d.1 (tip Λ d)) B

theorem around.full (h : around he ω B D) (hb : Aligned B) {d : Bond L} (hd : d ∉ D) :
    Commute (unperturbed ω d.1 (tip Λ d)) B := by
  have hp : Commute (active d.1 (tip Λ d)) B := by
    unfold active good
    exact ((Commute.one_left _).sub_left (hb _)).mul_left
      ((Commute.one_left _).sub_left (hb _))
  rw [unperturbed,make_adj,make]
  exact (hp.mul_left (h d hd)).mul_left ((h d hd).mul_left hp)

theorem around.eq (h : around he ω B D) (hb : Aligned B) (r e : ℝ) :
    bracket (K he ω r e) B + (r^2) • bracket (Exchange.sum Λ (unperturbed ω)) B =
    (-r) • ∑ d ∈ D, edgeDelta he ω r B d := by
  have ha : Commute (atomic (Site L)) B :=
    (Commute.sum_left _ _ _ fun i _ => hb i).smul_left _
  have hx : Commute ((e:ℂ) • (1:Operator (Site L))) B := (Commute.one_left _).smul_left _
  have hz : ∑ d, edgeDelta he ω r B d = ∑ d ∈ D, edgeDelta he ω r B d := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro d _ hd
    simp [edgeDelta,bracket,(h d hd).eq,(h.full hb hd).eq]
  rw [K,centered_eq,Current.left_sub,Current.left_sub,show bracket (atomic (Site L)) B = 0
    from sub_eq_zero.mpr ha,show bracket ((e:ℂ) • (1:Operator (Site L))) B = 0
    from sub_eq_zero.mpr hx,Current.left_smul,Complex.coe_smul,← sum_transfer ω Λ,← hz]
  simp only [edgeDelta,Exchange.sum,sum_bracket,Finset.sum_sub_distrib,← Finset.smul_sum]
  module

def motionError (T r : ℝ) := 16 * pairCost T r + 32 * (defectCost T r)^2

theorem effective_motion (h : around he ω B D) (hb : Aligned B) (hk : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) {s t : ℝ} (hs : T ≤ s) (hu : T ≤ t) :
    ‖surround (K he ω r e) s t
      (bracket (K he ω r e) B + (r^2) • bracket (Exchange.sum Λ (unperturbed ω)) B)‖ ≤
      |r| * ((D.card:ℝ) * (motionError T r * ‖B‖)) := by
  rw [h.eq hb,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_neg]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (abs_nonneg _)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ (fun d _ => ?_)
  exact response_bound ω (suppression d hk ht hr hs) (suppression d hk ht hr hu) hb
    (show d.1 ≠ tip Λ d from (squareBox he).ne _ _)

theorem cost_cubic (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8)
    (hT : Real.exp (-T/4) ≤ r^2) : motionError T r ≤ 1200000000 * r^2 := by
  have h1 : |r| ≤ 1/11520 := by norm_num [price] at hr;linarith
  have he' := (Real.exp_le_exp.mpr (show -T ≤ -T/4 by linarith)).trans hT
  have hb : blemish T r ≤ 40000000 * r^2 := by
    unfold blemish loss
    norm_num [price]
    have hh := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-T)).le
    nlinarith only [hh,hT,he',sq_abs r,sq_nonneg r]
  have hp : defectCost T r ≤ 4000 * |r| := by
    unfold defectCost
    nlinarith only [hb,mul_le_mul_of_nonneg_right h1 (abs_nonneg r),sq_abs r,abs_nonneg r]
  have hn : 0 ≤ defectCost T r := by unfold defectCost blemish loss;positivity
  have hc : pairCost T r ≤ 41000000 * r^2 := by
    unfold pairCost
    nlinarith only [hb,mul_le_mul_of_nonneg_left hp (abs_nonneg r),sq_abs r,sq_nonneg r]
  unfold motionError
  have hs := pow_le_pow_left₀ hn hp 2
  rw [mul_pow,sq_abs] at hs
  linarith only [hc,hs,sq_nonneg r]

theorem cubic (h : around he ω B D) (hb : Aligned B) (hk : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) (hT : Real.exp (-T/4) ≤ r^2)
    {s t : ℝ} (hs : T ≤ s) (hu : T ≤ t) :
    ‖surround (K he ω r e) s t
      (bracket (K he ω r e) B + (r^2) • bracket (Exchange.sum Λ (unperturbed ω)) B)‖ ≤
      1200000000 * (D.card:ℝ) * |r|^3 * ‖B‖ := by
  refine (effective_motion h hb hk ht hr hs hu).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cost_cubic ht hr hT)
    (norm_nonneg _)) (by positivity)) (abs_nonneg _)).trans_eq ?_)
  rw [pow_succ |r| 2,sq_abs]
  ring

end Charge
end Hubbard.Electron

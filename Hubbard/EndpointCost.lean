module

public import Hubbard.SiteDeletion

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge
namespace Cut
variable {X : Type} [Fintype X] (o : Ordering X)
    {i j k : X} {Y : Finset X} {A : Operator X} {t u e : ℝ}

variable (v : Ket X)

theorem flip_eval {c : ℝ} (hf : Flips i A) (hs : Aᴴ = A) (hb : ‖A‖ ≤ c) :
    ‖ev v A‖ ≤ 2*c*‖Bound.vector (bad i *ᵥ v)‖*‖Bound.vector v‖ := by
  have h₁ := Bound.product v (bad i) A
  have h₂ := Bound.product v A (bad i)
  rw [bad_adj] at h₁
  rw [hs] at h₂
  have ha := (Bound.vec_mul A v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  conv_lhs => rw [← show bad i * A + A * bad i = A from hf,ev_add]
  exact (norm_add_le _ _).trans ((add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))).trans_eq (by ring))

theorem young (t c a b : ℝ) (hu : 0 < u) :
    |t| * (2*c*a*b) ≤ u/16 * a^2 + 16*c^2 * (t^2/u)*b^2 := by
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,← mul_assoc u _ (b^2),mul_left_comm u _ (t^2/u),mul_div_cancel₀ _ hu.ne']
  have hh := sq_nonneg (u*a/4-4*c*|t| * b)
  rw [← sq_abs t]
  nlinarith only [hh]

theorem flip_cost {c : ℝ} (hu : 0 < u) (t : ℝ) (hf : Flips i A) (hs : Aᴴ = A) (hb : ‖A‖ ≤ c) :
    |t| * ‖ev v A‖ ≤ u/16 * (ev v (bad i)).re + 16*c^2 * (t^2/u)*mass v := by
  refine (mul_le_mul_of_nonneg_left (flip_eval v hf hs hb) (abs_nonneg t)).trans
    ((young t c _ _ hu).trans_eq ?_)
  rw [Bound.vec_mass,Bound.vec_mass,mass_proj v (bad_adj i) (bad_sq i)]

def tariff (t u : ℝ) (i : X) := u/16 * (ev v (bad i)).re + 256*(t^2/u)*mass v

theorem tariff_nonneg (t : ℝ) (hu : 0 < u) (i : X) : 0 ≤ tariff v t u i := by
  have h := proj_nn v (bad_adj i) (bad_sq i)
  have hm := mass_nonneg v
  unfold tariff
  positivity

theorem transfer_cost (t : ℝ) (hu : 0 < u) (h : i ≠ j) :
    t*(ev v (Exchange.transfer o i j)).re ≤ tariff v t u i := by
  have he := flip_cost v hu t (transfer_flip o h) (transfer_adj o i j) (transfer_norm o i j)
  rw [show (16:ℝ)*4^2=256 by norm_num] at he
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans he

def fee (Y : Finset X) (t u : ℝ) (i : X) := if i ∈ Y then tariff v t u i else 0

theorem fee_nn (Y : Finset X) (t : ℝ) (hu : 0 < u) (i : X) : 0 ≤ fee v Y t u i :=
  by unfold fee;split;exact tariff_nonneg v t hu i;exact le_rfl

theorem link_price (Y : Finset X) (t : ℝ) (hu : 0 < u) (h : i ≠ j) :
    t*(ev v (if i ∈ Y ∨ j ∈ Y then Exchange.transfer o i j else 0)).re ≤
      fee v Y t u i + fee v Y t u j := by
  have ha := fee_nn v Y t hu
  split
  next ht =>
    rcases ht with hi|hj
    · refine le_add_of_le_of_nonneg ?_ (ha _)
      rw [fee,ite_eq_left hi]
      exact transfer_cost o v t hu h
    refine le_add_of_nonneg_of_le (ha _) ?_
    rw [fee,ite_eq_left hj,transfer_swap]
    exact transfer_cost o v t hu h.symm
  simpa [ev] using add_nonneg (ha i) (ha j)

def removed (G : Lattice X) (Y : Finset X) :=
  ∑ a : Edge X, if a.1 ∈ Y ∨ tip G a ∈ Y then Exchange.transfer o a.1 (tip G a) else 0

theorem decompose (G : Lattice X) (Y : Finset X) (t u e : ℝ) :
    Current.shifted G o t u e = retained o G Y t u e +
      (↑u/2:ℂ) • (∑ i ∈ Y, bad i) - (t:ℂ) • removed o G Y := by
  have hs : (∑ i, if i ∈ Y then 0 else bad i) + ∑ i ∈ Y, bad i = ∑ i, bad i := by
    rw [← Finset.univ_inter Y,← Finset.sum_ite_mem,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
  have he : (∑ a : Edge X, if a.1 ∈ Y ∨ tip G a ∈ Y then 0 else
     Exchange.transfer o a.1 (tip G a)) + removed o G Y = hopping G o := by
    rw [removed,← Finset.sum_add_distrib,← sum_transfer o G,Exchange.sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
  rw [Current.shifted,centered,H,retained]
  rw [sum_bad o] at hs
  rw [← he,smul_add,neg_smul,neg_smul]
  rw [show (∑ i ∈ Y, bad i) = _ from eq_sub_of_add_eq' hs]
  module

end Cut
end Hubbard.Electron

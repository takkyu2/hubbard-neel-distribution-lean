module

public import Hubbard.SandwichMode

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
variable {he ω} {T r e : ℝ} (d : Bond L)
local notation "j₀" => tip (squareBox he) d

def blemish (T r : ℝ) := loss T r 2 + Real.exp (-T) * |r| * 16

def defectCost (T r : ℝ) := blemish T r + |r| * 16

def pairCost (T r : ℝ) := blemish T r + |r| * (20 * defectCost T r)


theorem shift_norm (h : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) :
    ‖(bad i - r • outgoing he ω i) * heat (K he ω r e) T‖ ≤ blemish T r := by
  have hh : bad i - r • outgoing he ω i =
      firstResidual he ω i T r - Real.exp (-T) • r • outgoing he ω i := by
    rw [firstResidual,sub_smul,one_smul];abel
  rw [hh,sub_mul,Matrix.smul_mul,Matrix.smul_mul,blemish]
  refine (norm_sub_le ..).trans (add_le_add (first_pass h i ht hr) ?_)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (contraction_time h ht)).trans (outgoing_norm ..))) (abs_nonneg _)) (Real.exp_pos _).le

theorem single_norm (h : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) :
    ‖bad i * heat (K he ω r e) T‖ ≤ defectCost T r := by
  have hh := shift_norm i h ht hr
  rw [sub_mul,Matrix.smul_mul] at hh
  apply (norm_le_norm_sub_add _ (r • (outgoing he ω i * heat (K he ω r e) T))).trans
  refine add_le_add hh ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (contraction_time h ht)).trans
    (outgoing_norm ..))) (abs_nonneg _)

variable (he) in
theorem pair_expansion (ω : Ordering (Site L)) (r : ℝ) :
    pairR ω r d.1 j₀ = bad j₀ * (bad d.1 - r • outgoing he ω d.1) +
    r • (offPair he ω d * bad j₀) := by
  have h : bad j₀ * firstEdge he ω d = firstEdge he ω d := forces_defect he ω _ (fan_end he d)
  rw [pairR,both,(bad_comm d.1 j₀).eq,mul_sub,Matrix.mul_smul,
    ← (off_comm he ω d).eq,offPair,mul_sub,h,smul_sub,firstEdge]
  abel

theorem pair_norm (h : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) :
    ‖pairR ω r d.1 j₀ * heat (K he ω r e) T‖ ≤ pairCost T r := by
  rw [pair_expansion he,add_mul,Matrix.smul_mul,mul_assoc,mul_assoc]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (Bound.proj (bad_adj _) (bad_sq _))).trans (shift_norm d.1 h ht hr))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Bound.mul (off_norm ..) (single_norm _ h ht hr)) (abs_nonneg _)

theorem suppression (h : (K he ω r e).PosSemidef)
    (ht : 0 ≤ T) (hr : |r| * price 24 2 ≤ 1/8) {s : ℝ} (hs : T ≤ s) :
    Suppressed ω d.1 j₀ r (defectCost T r) (pairCost T r) (heat (K he ω r e) s) :=
  ⟨heat_adj h _, contraction_time h (ht.trans hs), (later h hs _).trans
    (missing_estimate (single_norm d.1 h ht hr) (single_norm j₀ h ht hr)),
    (later h hs _).trans (pair_norm d h ht hr)⟩

end Charge
end Hubbard.Electron

module

public import Hubbard.SiteChange

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

open IMS IMS.Frame
variable {ι : Type} [Fintype ι] {l : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H₀ b : ℝ} {S : Finset X}

variable {κ : Type} [Fintype κ] {Z : κ → Finset X} {W : ℝ}

variable {G}

omit [Fintype X] in
theorem Overlap.slope_small (h : Overlap Z W) (hs : Slope G S s b) (hb : 0 ≤ b)
    (hb' : W*b ≤ 1) (z : κ) (r : Space X) : |s r - s (freeze (Z z) r)| ≤ 1 :=
  hs.sites.small (Z z) (W:=b) (by intro i;split <;> simp [hb])
    ((mul_le_mul_of_nonneg_right (h.support z) hb).trans hb') r

omit [Fintype X] in
theorem Overlap.cost_small (h : Overlap Z W) (hc : Cost G Y a l B H₀)
    (ha : ∀ j, W*|H₀*a j| ≤ 1) (z : κ) (r : Space X) (j : ι) :
    |l j r - l j (freeze (Z z) r)| ≤ 1 :=
  (hc.sites j).small (Z z) (W:=|H₀*a j|) (by intro i;unfold incident;split <;> simp;positivity)
    ((mul_le_mul_of_nonneg_right (h.support z) (abs_nonneg _)).trans (ha j)) r

theorem Overlap.slope_squares (h : Overlap Z W) (hs : Slope G S s b) (r : Space X) :
    (∑ z, (s r-s (freeze (Z z) r))^2) ≤ W^2 * (S.card*b^2) := by
  refine (h.squares hs.sites r).trans_eq ?_
  simp only [ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    ← Finset.sum_filter]
  simp

theorem Overlap.cost_squares (h : Overlap Z W) (hc : Cost G Y a l B H₀) (r : Space X) :
    (∑ z, ∑ j, 4*(l j r-l j (freeze (Z z) r))^2*probability (l j r)) ≤
      4*W^2*H₀^2*fee Y a l r := by
  rw [Finset.sum_comm,fee,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have hx := h.squares (hc.sites j) r
  simp only [sq_abs,mul_pow,← Finset.mul_sum,incident_area] at hx
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by norm_num : (0:ℝ) ≤ 4)) (prob_bounds (l j r)).1).trans_eq ?_
  ring

omit [Fintype X] in
theorem fee_nonneg (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Space X → ℝ) (r : Space X) :
    0 ≤ fee Y a l r :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (prob_bounds _).1

theorem penalty_dominates (B H : ℝ) : 8*H^2 ≤ penalty B H := by
  unfold penalty
  nlinarith only [sq_nonneg (4*B*H^2),sq_nonneg (4*H^2),sq_nonneg (4*H^2-1)]

theorem Overlap.weight_squares (h : Overlap Z W) (hs : Slope G S s b)
    (hb : 0 ≤ b) (hb' : W*b ≤ 1) (hc : Cost G Y a l B H₀) (ha : ∀ j, W*|H₀*a j| ≤ 1)
    (r : Space X) :
    (∑ z, ∑ σ, (rayWeight s l σ r - rayWeight s l σ (freeze (Z z) r))^2) ≤
      W^2 * price S b B H₀ Y a s l r := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun z _ =>
    weight_dist (h.slope_small hs hb hb' z r) (h.cost_small hc ha z r))).trans ?_
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,price,
    ← mul_assoc (W^2)]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (h.slope_squares hs r) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    nlinarith only [show 0 ≤ W^2*b^2*(S.card:ℝ) by positivity]
  refine (mul_le_mul_of_nonneg_left (h.cost_squares hc r) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have ht := mul_le_mul_of_nonneg_left (penalty_dominates B H₀)
    (mul_nonneg (sq_nonneg W) (fee_nonneg Y a l r))
  linarith only [ht]

def mismatch (μ : Measure (Space X)) (u : Space X → ℝ) (Z : Finset X) :=
  ∫ r, (u r-u (freeze Z r))^2 ∂μ

def billTotal (μ : Measure (Space X)) (S : Finset X) (b B H : ℝ) (Y : ι → Finset X)
    (a : ι → ℝ) (s : Space X → ℝ) (l : ι → Space X → ℝ) :=
  ∫ r, price S b B H Y a s l r ∂μ

theorem Overlap.mismatches (μ : Measure (Space X)) [IsFiniteMeasure μ]
    (h : Overlap Z W) (hs : Slope G S s b) (hb : 0 ≤ b) (hb' : W*b ≤ 1)
    (hc : Cost G Y a l B H₀) (ha : ∀ j, W*|H₀*a j| ≤ 1)
    (cs : Continuous s) (cl : ∀ j, Continuous (l j)) :
    (∑ σ, ∑ z, mismatch μ (rayWeight s l σ) (Z z)) ≤ W^2 * billTotal μ S b B H₀ Y a s l := by
  let F (z : κ) (σ : Config ι) (r : Space X) :=
    (rayWeight s l σ r - rayWeight s l σ (freeze (Z z) r))^2
  have ci z σ : Continuous (F z σ) := by
    unfold F
    exact ((rayWeight_cont cs cl σ).sub
      ((rayWeight_cont cs cl σ).comp (freeze_cont _))).pow 2
  have hi z σ := (ci z σ).integrable_of_hasCompactSupport (μ:=μ) (.of_compactSpace _)
  have hj z := integrable_finsetSum Finset.univ fun σ _ => hi z σ
  rw [Finset.sum_comm,billTotal,← integral_const_mul]
  change (∑ z, ∑ σ, ∫ r, F z σ r ∂μ) ≤ _
  simp_rw [← integral_finsetSum _ (fun σ _ => hi _ σ)]
  rw [← integral_finsetSum _ (fun z _ => hj z)]
  exact integral_mono (integrable_finsetSum _ fun z _ => hj z)
    (((price_cont S b B H₀ Y a cs cl).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (h.weight_squares hs hb hb' hc ha)

end Readout
end Hubbard.Electron

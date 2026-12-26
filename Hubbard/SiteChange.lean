module

public import Hubbard.Unfreeze
public import Hubbard.ReadEnergy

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

theorem two_parts (x y u v : ℝ) :
    (x*u-y*v)^2 ≤ 2*x^2*(u-v)^2 + 2*(x-y)^2*v^2 := by
  nlinarith only [sq_nonneg (x*(u-v)-(x-y)*v)]

theorem expWeight_dist {x y : ℝ} (h : |x-y| ≤ 1) :
    (Real.exp (x/2)-Real.exp (y/2))^2 ≤ (x-y)^2*Real.exp x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (exp_difference h) 2
  rw [sq_abs,mul_pow,sq_abs,← Real.exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(x/2) = x by push_cast;ring] at hh
  exact hh

omit [Fintype X] in
theorem weight_dist {r r' : Space X} (hs : |s r-s r'| ≤ 1)
    (hl : ∀ j, |l j r-l j r'| ≤ 1) :
    (∑ σ, (rayWeight s l σ r - rayWeight s l σ r')^2) ≤
      (2*(s r-s r')^2 + 2*∑ j, 4*(l j r-l j r')^2*probability (l j r))*Real.exp (s r) := by
  unfold rayWeight
  simp only [mul_comm (choiceWeight _ _ _) (Real.exp _)]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun σ _ => two_parts _ _ _ _).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,choice_total,mul_one,
    ← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(s r/2) = s r by push_cast;ring,add_comm,add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (expWeight_dist hs) (by norm_num)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (choice_dist hl) (by norm_num)) (Real.exp_pos _).le

def SiteBound (f : Space X → ℝ) (w : X → ℝ) : Prop :=
  ∀ i r r', (∀ j, j ≠ i → r j = r' j) → |f r - f r'| ≤ w i

variable {G} {w : X → ℝ}

omit [Fintype X] in
theorem Slope.sites (hs : Slope G S s b) :
    SiteBound s (fun i => if i ∈ S then b else 0) :=
  fun i r r' h => hs i true r r' (fun j hj _ => h j hj)

omit [Fintype X] in
theorem Cost.sites (hc : Cost G Y a l B H₀) (j : ι) :
    SiteBound (l j) (fun i => |H₀ * incident Y a i j|) := by
  intro i r r' he
  have hh := (hc.cost i true r r' (fun k hk _ => he k hk) j).2
  exact (sq_le_sq.mp (by rw [mul_pow];exact hh))

omit [Fintype X] in
theorem SiteBound.change (hw : SiteBound s w) (Z : Finset X) (r : Space X) :
    |s r - s (freeze Z r)| ≤ ∑ i ∈ Z, w i := by
  induction Z using Finset.induction_on with
  | empty =>
    rw [show freeze ∅ r = r by funext i;simp [freeze]]
    simp
  | @insert i Z hi ih =>
    have he : ∀ j, j ≠ i → freeze Z r j = freeze (insert i Z) r j := by
      intro j hj;simp [freeze,hj]
    rw [Finset.sum_insert hi,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add ih (hw _ _ _ he))

omit [Fintype X] in
theorem SiteBound.small {W : ℝ} (hw : SiteBound s w) (Z : Finset X)
    (hw' : ∀ i, w i ≤ W) (hz : Z.card*W ≤ 1) (r : Space X) :
    |s r - s (freeze Z r)| ≤ 1 :=
  (hw.change Z r).trans ((Finset.sum_le_card_nsmul Z w W (fun i _ => hw' i)).trans
    (by rwa [nsmul_eq_mul]))

omit [Fintype X] in
theorem SiteBound.square (hw : SiteBound s w) (Z : Finset X) (r : Space X) :
    (s r - s (freeze Z r))^2 ≤ (Z.card:ℝ)*∑ i ∈ Z, w i^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (hw.change Z r) 2
  rw [sq_abs] at he
  exact he.trans (by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Z (fun _ => (1:ℝ)) w)

variable {κ : Type} [Fintype κ] {Z : κ → Finset X} {W : ℝ}

structure Overlap (Z : κ → Finset X) (W : ℝ) : Prop where
  nonneg : 0 ≤ W
  support : ∀ z, ((Z z).card:ℝ) ≤ W
  cover : ∀ i, ((Finset.univ.filter (fun z => i ∈ Z z)).card:ℝ) ≤ W

theorem Overlap.collect (h : Overlap Z W) {c : X → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (∑ z, ∑ i ∈ Z z, c i) ≤ W * ∑ i, c i := by
  have he (z) : (∑ i ∈ Z z, c i) = ∑ i, if i ∈ Z z then c i else 0 := by
    rw [← Finset.sum_filter];simp
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.cover i) (hc i)

theorem Overlap.squares (h : Overlap Z W) (hw : SiteBound s w) (r : Space X) :
    (∑ z, (s r-s (freeze (Z z) r))^2) ≤ W^2 * ∑ i, w i^2 := by
  have hh (z) := (hw.square (Z z) r).trans
    (mul_le_mul_of_nonneg_right (h.support z) (by positivity))
  refine (Finset.sum_le_sum (s:=Finset.univ) fun z _ => hh z).trans ?_
  rw [← Finset.mul_sum,pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.collect (fun i => sq_nonneg (w i))) h.nonneg

end Readout
end Hubbard.Electron

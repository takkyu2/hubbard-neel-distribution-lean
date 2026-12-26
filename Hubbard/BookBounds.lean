module

public import Hubbard.VolumeRatios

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

theorem band_card (h : A.top ≤ A.rank) : (Compass.band A).card ≤ A.rank+1 := by
  rw [Compass.band,Nat.card_Icc];omega

theorem book_card (A : Stage) {i j : ℕ} (hj : j ≤ A.rank) :
    (book A i j).card ≤ (A.rank+1)*(64*2^(A.rank-i))^2 := by
  apply card_biUnion_le.trans
  have he (l) (hl : l ∈ Icc i j) : (sheet A l).card ≤ (64*2^(A.rank-i))^2 := by
    rw [sheet_size,lanes]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.sub_le_sub_left (mem_Icc.mp hl).1 _))) _
  apply (sum_le_sum he).trans
  rw [sum_const,smul_eq_mul,Nat.card_Icc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem book_real (A : Stage) {i j : ℕ} (hj : j ≤ A.rank) :
    ((book A i j).card:ℝ) ≤ 4096*((A.rank:ℝ)+1) * exp (2*logEdge (A.rank-i)) := by
  apply ((Nat.cast_le (α:=ℝ)).mpr (book_card (i:=i) A hj)).trans_eq
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num,exp_nat_mul,exp_edge]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem book_rate (i r : ℕ) (hx : logEdge (r-i) ≤ x * logEdge r) :
    exp (2*logEdge (r-i)) ≤ powR (logEdge r) (2*x) := by
  rw [powR,exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by norm_num)

theorem every_book :
    ∀ᶠ r : ℕ in atTop, ∀ A : Stage, A.rank = r → A.top ≤ r →
      (A.allBook.card:ℝ) ≤ powR (logEdge r) 3 := by
  filter_upwards [exp_factor 4096 (by norm_num : (0:ℝ) < 1)] with r hr
  rintro A rfl ht
  apply (book_real A ht).trans
  have he := book_rate A.middle A.rank (x:=1) (scale_ratio' (by
    rw [one_mul]; exact Nat.cast_le.mpr (Nat.sub_le _ _)))
  apply (mul_le_mul hr he (exp_pos _).le (Cascade.pos _ _).le).trans
  rw [← powR_add]
  norm_num

theorem split_left (r : ℕ) :
    logEdge (r-splitRank r) ≤ 6/100 * logEdge r := by
  have h : (100:ℝ)*↑(r-splitRank r) ≤ 6*r := by
    exact_mod_cast (show 100*(r-splitRank r) ≤ 6*r by unfold splitRank;omega)
  exact scale_ratio' (by linarith only [h])

theorem high_book (hr : Tall r) (Q : Design) (H : ℕ) :
    ((Q.stage H r).highBook.card:ℝ) ≤
      4096*((r:ℝ)+1) * powR (logEdge r) (12/100) := by
  have hh := (hr.order H).2.2.2.2.2.2
  apply (book_real (Q.stage H r) hh.le).trans
  have he := book_rate (splitRank r) r (split_left r)
  rw [show (2:ℝ)*(6/100) = 12/100 by norm_num] at he
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Hubbard.Compass.Scaling

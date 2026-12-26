module

public import Hubbard.WeightGroups

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange
namespace IMS
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {Y : Finset X} {A B : Operator X} {t u e : ℝ}
    {p q : Config X} {f g : Config X → ℝ} {ι : Type} [Fintype ι]

namespace Frame
variable (D : Frame o) (v : Ket X)

def normalize (f : ι → ℝ) (j : ι) := f j / length f

theorem normalize_sq {f : ι → ℝ} (hf : 0 < length f) :
    ∑ i, normalize f i ^ 2 = 1 := by
  simp only [normalize,div_pow,← Finset.sum_div]
  exact (congrArg (· / length f ^ 2) (length_sq f).symm).trans (div_self (by positivity))

theorem normalized_difference {f g : ι → ℝ} (hf : 0 < length f) (hg : 0 < length g) :
    ∑ i, (normalize f i - normalize g i)^2 ≤ 4 * (∑ i, (f i-g i)^2) / length f ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hf)).mpr
  rw [Finset.sum_mul]
  have he (i) : (normalize f i - normalize g i) * length f =
      (f i - g i) + (length g - length f)*normalize g i := by
    unfold normalize
    field_simp;ring
  have hh (i) : (normalize f i - normalize g i)^2 * length f ^ 2 ≤
      2*(f i-g i)^2 + 2*(length g-length f)^2*(normalize g i)^2 := by
    rw [← mul_pow,he]
    nlinarith only [sq_nonneg ((f i-g i)-(length g-length f)*normalize g i)]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,normalize_sq hg,
    sub_sq_comm (length g)]
  linarith [reverse f g]

def odds (x : ℝ) (b : Bool) : ℝ := if b then Real.exp (x/2) else 1

def flag (x : ℝ) := normalize (odds x)

def probability (x : ℝ) := flag x true ^ 2

theorem odds_pos (x : ℝ) : 0 < length (odds x) := by
  unfold length
  rw [Fintype.sum_bool]
  simp only [odds,Bool.false_eq_true,ite_true,ite_false]
  positivity

theorem flag_nn (x : ℝ) (b : Bool) : 0 ≤ flag x b :=
  div_nonneg (by unfold odds;split <;> positivity) (odds_pos x).le

theorem flag_sq (x : ℝ) : ∑ b, flag x b ^ 2 = 1 := normalize_sq (odds_pos x)

theorem probability_eq (x : ℝ) : probability x = 1 / (1+Real.exp (-x)) := by
  rw [probability,flag,normalize,div_pow,length_sq,Fintype.sum_bool]
  simp only [odds,ite_true,Bool.false_eq_true,ite_false,one_pow,
    ← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(x/2) = x by push_cast;ring,Real.exp_neg]
  have := Real.exp_pos x
  field_simp

theorem exp_difference {x y : ℝ} (h : |x-y| ≤ 1) :
    |Real.exp (x/2) - Real.exp (y/2)| ≤ |x-y| * Real.exp (x/2) := by
  have he : |(y-x)/2| = |x-y|/2 := by rw [abs_div,abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hx := Real.abs_exp_sub_one_le (show |(y-x)/2| ≤ 1 by rw [he];linarith)
  have h₀ := mul_le_mul_of_nonneg_right hx (Real.exp_pos (x/2)).le
  rw [he,← abs_of_pos (Real.exp_pos (x/2)),← abs_mul,sub_mul,one_mul,← Real.exp_add,
    show (y-x)/2+x/2 = y/2 by ring,abs_sub_comm,abs_of_pos (Real.exp_pos (x/2))] at h₀
  exact h₀.trans_eq (by ring)

theorem flag_bound {x y : ℝ} (h : |x-y| ≤ 1) :
    (∑ s, (flag x s - flag y s)^2) ≤ 4 * (x-y)^2 * probability x := by
  refine (normalized_difference (odds_pos x) (odds_pos y)).trans ?_
  have ht := pow_le_pow_left₀ (abs_nonneg _) (exp_difference h) 2
  rw [sq_abs,mul_pow,sq_abs] at ht
  rw [probability,flag,normalize,div_pow,Fintype.sum_bool]
  simp only [odds,ite_true,Bool.false_eq_true,ite_false,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero]
  rw [← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (sq_nonneg _)

def flags (l : ι → Config X → ℝ) (r : Config ι) (p : Config X) :=
  Coin.root (fun j => flag (l j p)) r

omit [Fintype X] [Fintype ι] in
theorem flag_law (l : ι → Config X → ℝ) (p : Config X) :
    Coin.Stochastic (fun j => flag (l j p)) := ⟨fun _ _ => flag_nn ..,fun _ => flag_sq _⟩

omit [Fintype X] in
theorem flags_norm (l : ι → Config X → ℝ) (p : Config X) :
    ∑ a, flags l a p ^ 2 = 1 := Coin.total (flag_law l p)

omit [Fintype X] in
theorem flags_marginal (l : ι → Config X → ℝ) (p : Config X) (j : ι) :
    ∑ a : Config ι, (if a j then flags l a p ^ 2 else 0) = probability (l j p) :=
  Coin.marginal (flag_law l p) j

omit [Fintype X] in
theorem flags_delta {l : ι → Config X → ℝ} (h : ∀ j, |l j p-l j q| ≤ 1) :
    variation (flags l) p q ≤ ∑ j, 4*(l j p-l j q)^2*probability (l j p) :=
  (Coin.distance (flag_law l p) (flag_law l q)).trans (Finset.sum_le_sum fun j _ =>
    flag_bound (h j))

end Frame

end IMS
end Hubbard.Electron

module

public import Hubbard.MomentProbe
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
noncomputable section
open Classical Filter Topology Set
namespace Hubbard.ChargeFlow
namespace Grid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n j : ℕ} {c t : ℝ} {f g : ℝ → E}

abbrev Index (n : ℕ) := Fin (2*n+1)

def center (n : ℕ) : Index n := ⟨n,by omega⟩

def node (i : Index n) : ℝ := ((-(n:ℝ)+(i.val:ℝ))/n)^2

def weight (i : Index n) : ℝ :=
  (-1:ℝ)^n * (((-1:ℝ)^(2*n-i.val)) * ((2*n).choose i.val:ℝ)) / Nat.centralBinom n

theorem zero_node (n : ℕ) : node (center n) = 0 := by simp [node,center]

theorem unit_weight (n : ℕ) : weight (center n) = 1 := by
  have hp : (0:ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  rw [weight,show (center n).val = n from rfl,show 2*n-n = n by omega,
    ← Nat.centralBinom_eq_two_mul_choose,← mul_assoc,← mul_pow]
  simp [hp.ne']

theorem weight_bound (i : Index n) : |weight i| ≤ 1 := by
  have hp : (0:ℝ) < Nat.centralBinom n := by exact_mod_cast Nat.centralBinom_pos n
  rw [weight,abs_div,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,
    one_pow,one_mul,one_mul,abs_of_pos hp,abs_of_nonneg (by positivity),
    div_le_one hp]
  exact_mod_cast Nat.choose_le_centralBinom i.val n



theorem node_inside (i : Index n) : node i ∈ Icc 0 1 := by
  by_cases h : n=0
  · subst n; simp [node]
  have hn : (0:ℝ)<n := by positivity
  have hi : (i.val:ℝ) ≤ 2*n := by exact_mod_cast (show i.val ≤ 2*n by omega)
  refine ⟨sq_nonneg _,?_⟩
  rw [node,sq_le_one_iff_abs_le_one,abs_div,abs_of_pos hn,div_le_one hn,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

theorem node_separated (i : Index n) (hi : i ≠ center n) :
    1 ≤ node i * (n:ℝ)^2 := by
  have h : i.val ≠ n := fun he => hi (Fin.ext he)
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [node,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  rcases lt_or_gt_of_ne h with hl|hl
  · have hh : (i.val:ℝ)+1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n from hl)
    nlinarith
  have hh : (n:ℝ)+1 ≤ i.val := by exact_mod_cast (show n+1 ≤ i.val from hl)
  nlinarith



theorem cancel (hj : j < n) : ∑ i : Index n, weight i * node i ^ j = 0 := by
  have hm := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R:=ℝ)
    (show 2*j < 2*n by omega)) (-(n:ℝ))
  rw [fwdDiff_iter_eq_sum_shift,← Fin.sum_univ_eq_sum_range] at hm
  simp only [Pi.zero_apply,zsmul_eq_mul,nsmul_eq_mul,mul_one,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at hm
  have hh (i : Index n) : weight i * node i ^ j =
      ((-1:ℝ)^n / Nat.centralBinom n / (n:ℝ)^(2*j)) *
        ((-1:ℝ)^(2*n-i.val) * ((2*n).choose i.val:ℝ) *
          (-(n:ℝ)+(i.val:ℝ))^(2*j)) := by
    rw [node,weight,← pow_mul,div_pow];ring
  simp only [hh,← Finset.mul_sum]
  rw [hm,mul_zero]

def count (n : ℕ) := (2*(n:ℝ)+1)

theorem count_pos (n : ℕ) : 0 < count n := by unfold count;positivity

theorem sum_le (C : ℝ) (a : Index n → ℝ) (ha : ∀ i, a i ≤ C) :
    ∑ i, a i ≤ count n * C := by
  refine (Finset.sum_le_sum (fun i _ => ha i)).trans_eq ?_
  simp [Index,count]

def sample (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 1) : Probe n where
  size := 2*n+1
  point i := t*node i
  coef i := weight i / count n
  inside i := ⟨mul_nonneg ht.1 (node_inside i).1,
    (mul_le_of_le_one_left (node_inside i).1 ht.2).trans (node_inside i).2⟩
  mass := by
    refine (sum_le (1/count n) _ (fun i => ?_)).trans_eq ?_
    · rw [abs_div,abs_of_pos (count_pos n)]
      exact div_le_div_of_nonneg_right (weight_bound i) (count_pos n).le
    exact mul_one_div_cancel (count_pos n).ne'
  cancel j hj := by
    have he (i : Index n) : weight i/count n * (t*node i)^j =
        (t^j/count n)*(weight i*node i^j) := by rw [mul_pow];ring
    simp only [he,← Finset.mul_sum,cancel hj,mul_zero]


end Grid
end Hubbard.ChargeFlow

module

public import Hubbard.StripCost

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {ι : Type} {s E T : Finset ι} {i : ι} {d K : ℕ}
  {A B P Q ρ : ℝ} {F H : (ι → ℂ) → ℂ}
variable {a u e : ℝ}
variable [DecidableEq ι]
variable {L : ℕ → Finset ι} {r j h : ℕ}

/-- Each choice may consist of a row and a column. At most two choices
inspect a given vertex. This also allows treating shared corners as one variable. -/
structure Strips (L : ℕ → Finset ι) (r n : ℕ) : Prop where
  short : ∀ j < r, (L j).card ≤ n
  load : ∀ i : ι, ((range r).filter (fun j => i ∈ L j)).card ≤ 2

theorem Strips.count (hL : Strips L r n) (hj : j ≤ r) (E : Finset ι) :
    (∑ l ∈ range j, (L l ∩ E).card) ≤ 2*E.card := by
  have he (l : ℕ) :
      (L l ∩ E).card = ∑ i ∈ E, if i ∈ L l then (1:ℕ) else 0 := by
    rw [← sum_filter,show E.filter (fun i => i ∈ L l) = L l ∩ E by ext;simp [and_comm]]
    simp
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum (g:=fun _ => 2) (fun i _ => ?_)).trans_eq (by simp [mul_comm])
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (card_le_card (filter_subset_filter _ (range_mono hj))).trans (hL.load i)

def skipped (d : ℕ) (L : ℕ → Finset ι) (j : ℕ) (z : ι → ℂ) :=
  ∏ l ∈ range j, (1 - mark d (L l) ∅ z)

def attempt (d : ℕ) (L : ℕ → Finset ι) (j : ℕ) (T : Finset ι) (z : ι → ℂ) :=
  mark d (L j) T z * skipped d L j z

theorem attempts (d : ℕ) (L : ℕ → Finset ι) (r : ℕ) (z : ι → ℂ) :
    ∑ j ∈ range r, attempt d L j ∅ z = 1 - skipped d L r z := by
  induction r with
  | zero => simp [skipped]
  | succ j ih =>
    rw [sum_range_succ,ih,attempt]
    simp only [skipped,prod_range_succ]
    ring

theorem Tune.skips (hu : Tune P Q ρ d n a u e) (hl : Strips L r n)
    (hj : j ≤ r) (hE : E.card ≤ K) :
    Rated E P Q ρ (skipped d L j) (e^j * u^(2*K)) := by
  apply (Rated.prod (range j) (F:=fun l z => 1 - mark d (L l) ∅ z)
    (A:=fun l => e * u ^ (L l ∩ E).card)
    (fun l h => hu.residual (hl.short _ ((mem_range.mp h).trans_le hj)) E)).mono
  rw [prod_mul_distrib,prod_const,card_range,prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu.charge
    ((hl.count hj E).trans (Nat.mul_le_mul_left 2 hE))) (pow_nonneg hu.lo.le _)

theorem Tune.offer (hu : Tune P Q ρ d n a u e) (hl : Strips L r n)
    (hj : j < r) (hE : E.card ≤ K) (ht : T.card ≤ 2) :
    Rated E P Q ρ (attempt d L j T) (2 * a^2 * u^(3*K)) := by
  apply ((hu.strip (hl.short j hj) E T).mul (hu.skips hl hj.le hE)).mono
  have hc := pow_le_pow_left₀ (zero_le_one.trans hu.loss_ge) hu.loss_le (L j ∩ E).card
  have ha := zero_le_one.trans hu.hi
  have hh := zero_le_one.trans hu.loss_ge
  have hv := zero_le_one.trans hu.charge
  have he := hu.lo
  have hd := hc.trans (pow_le_pow_right₀ hu.charge ((card_le_card inter_subset_right).trans hE))
  refine (mul_le_mul
    (mul_le_mul (mul_le_mul (by linarith only [hu.eps] : 1+e ≤ 2) hd (by positivity) (by norm_num))
      (pow_le_pow_right₀ hu.hi ht) (by positivity) (by positivity))
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ he.le hu.eps)) (by positivity)
    (by positivity)).trans_eq ?_
  rw [show 3*K = K + 2*K by omega,pow_add]
  ring

end Hubbard.Trig

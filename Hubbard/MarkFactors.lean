module

public import Hubbard.VertexTransfer

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {ι : Type} {s E T : Finset ι} {i : ι} {d K : ℕ}
  {A B P Q ρ : ℝ} {F H : (ι → ℂ) → ℂ}
variable {a u e : ℝ}

def seriesPoly (d : ℕ) (z : ℂ) := ∑ l ∈ range d, z^l

theorem seriesPoly_id (d : ℕ) (z : ℂ) : seriesPoly d z * (1-z) = 1-z^d := by
  unfold seriesPoly
  linear_combination -geom_sum_mul z d

theorem Rated.series (hp : 0 ≤ P) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hf : ∀ n : ℕ, Rated E P Q ρ (fun z => F z ^ n) (P * ρ^n)) (d : ℕ) :
    Rated E P Q ρ (fun z => seriesPoly d (F z)) (P/(1-ρ)) := by
  have h := Rated.sum (range d) (F:=fun l z => F z ^ l)
    (A:=fun l => P*ρ^l) (fun j _ => hf j)
  apply h.mono
  rw [← mul_sum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (((hasSum_geometric_of_lt_one hr hr').summable.sum_le_tsum (range d)
      (fun i _ => pow_nonneg hr i)).trans_eq (hasSum_geometric_of_lt_one hr hr').tsum_eq) hp

theorem Rated.geom (ha : 0 ≤ a) (ha' : a < 1) (hf : Rated E P Q ρ F a) (d : ℕ) :
    Rated E P Q ρ (fun z => seriesPoly d (F z)) (1-a)⁻¹ := by
  apply (Rated.sum (range d) (F:=fun l z => F z ^ l) (A:=fun l => a^l)
    (fun j _ => hf.pow j)).mono
  exact ((hasSum_geometric_of_lt_one ha ha').summable.sum_le_tsum (range d)
    (fun i _ => pow_nonneg ha i)).trans_eq (hasSum_geometric_of_lt_one ha ha').tsum_eq

theorem Rated.large (hq : 1 ≤ Q) (hf : Rated E P Q ρ F Q) (d : ℕ) :
    Rated E P Q ρ (fun z => seriesPoly d (F z)) (d * Q^d) := by
  apply (Rated.sum (range d) (F:=fun l z => F z ^ l) (A:=fun l => Q^l)
    (fun j _ => hf.pow j)).mono
  exact (sum_le_sum (s:=range d) (fun i hi => pow_le_pow_right₀ hq (mem_range.mp hi).le)).trans_eq
    (by simp)

variable [DecidableEq ι]

/-- Each marked vertex has its divisor cancelled algebraically. -/
def mark (d : ℕ) (s T : Finset ι) (z : ι → ℂ) :=
  ∏ i ∈ s, if i ∈ T then seriesPoly d (z i) else 1 - z i ^ d

theorem mark_none (d : ℕ) (s : Finset ι) (z : ι → ℂ) :
    mark d s ∅ z = ∏ i ∈ s, (1 - z i ^ d) := by simp [mark]

theorem mark_insert (hs : i ∈ s) (ht : i ∉ T) (d : ℕ) (z : ι → ℂ) :
    mark d s (insert i T) z * (1 - z i) = mark d s T z := by
  have he : (1 - z i) = ∏ j ∈ s, if j = i then (1-z j) else 1 := by simp [hs]
  unfold mark
  rw [he,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp [ht,seriesPoly_id]
  simp [h]

theorem mark_one (hs : i ∈ s) (d : ℕ) (z : ι → ℂ) :
    mark d s {i} z * (1 - z i) = mark d s ∅ z :=
  mark_insert hs (notMem_empty i) d z

theorem mark_second {j : ι} (hj : j ∈ s) (hi : j ≠ i) (d : ℕ) (z : ι → ℂ) :
    mark d s {i,j} z * (1 - z j) = mark d s {i} z := by
  rw [pair_comm]
  exact mark_insert hj (by simpa) _ _

theorem mark_step {j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (d : ℕ) (z : ι → ℂ) (x : ι → ℂ) :
    mark d s {j} z * x j - mark d s {i} z * x i =
      mark d s {i,j} z * ((1-z i)*x j - (1-z j)*x i) := by
  rw [mul_sub,← mul_assoc,← mul_assoc,mark_insert hi (by simp [hij]),
    mark_second hj hij.symm]

end Hubbard.Trig

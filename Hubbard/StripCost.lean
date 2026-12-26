module

public import Hubbard.MarkFactors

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

def loss (Q : ℝ) (d : ℕ) := ((d:ℝ)+2) * Q^d

structure Tune (P Q ρ : ℝ) (d n : ℕ) (a u e : ℝ) : Prop where
  p : 1 ≤ P
  q : 1 ≤ Q
  r : 0 ≤ ρ
  speed : ρ < 1
  hi : 1 ≤ a
  charge : 1 ≤ u
  lo : 0 < e
  eps : e ≤ 1
  geom : P / (1-ρ) ≤ a
  precision : (1 + P*ρ^d)^n ≤ 1+e
  width : 3 * loss Q d ≤ e*u

theorem Tune.loss_ge (h : Tune P Q ρ d n a u e) : 1 ≤ loss Q d :=
  one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) d]) (one_le_pow₀ h.q)

theorem Tune.loss_le (h : Tune P Q ρ d n a u e) : loss Q d ≤ u := by
  have hh := mul_le_of_le_one_left (zero_le_one.trans h.charge) h.eps
  linarith only [hh,h.width,h.loss_ge]

theorem Tune.base (h : Tune P Q ρ d n a u e) : 1 ≤ 1 + P*ρ^d :=
  le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans h.p) (pow_nonneg h.r d))

theorem Tune.vertex (h : Tune P Q ρ d n a u e) (E T : Finset ι) (i : ι) :
    Rated E P Q ρ (fun z => if i ∈ T then seriesPoly d (z i) else 1 - z i ^ d)
      ((1 + P*ρ^d) * (if i ∈ E then loss Q d else 1) * (if i ∈ T then a else 1)) := by
  have hm := h.loss_ge
  have hq := one_le_pow₀ h.q (n:=d)
  have hv := one_le_mul_of_one_le_of_one_le h.base hm
  have hl := le_mul_of_one_le_left (zero_le_one.trans hm) h.base
  by_cases hi : i ∈ E
  · have hi' := Rated.bad (P:=P) (ρ:=ρ) (Q:=Q) hi
    by_cases ht : i ∈ T
    · simp only [hi,ht,↓reduceIte]
      apply (Rated.large h.q hi' d).mono
      refine le_trans ?_ <| hl.trans (le_mul_of_one_le_right (zero_le_one.trans hv) h.hi)
      unfold loss
      nlinarith
    simp only [hi,ht,↓reduceIte,mul_one]
    apply (Rated.one.sub (hi'.pow d)).mono
    refine le_trans ?_ hl
    unfold loss
    nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  by_cases ht : i ∈ T
  · simp only [hi,ht,↓reduceIte,mul_one]
    apply (Rated.series (F:=fun z => z i) (zero_le_one.trans h.p) h.r h.speed
      (fun j => Rated.safe hi j) d).mono
    exact h.geom.trans (le_mul_of_one_le_left (zero_le_one.trans h.hi) h.base)
  simp only [hi,ht,↓reduceIte,mul_one]
  exact Rated.one.sub (Rated.safe hi d)

theorem Tune.strip (h : Tune P Q ρ d n a u e) (hs : s.card ≤ n) (E T : Finset ι) :
    Rated E P Q ρ (mark d s T) ((1+e) * loss Q d ^ (s ∩ E).card * a ^ T.card) := by
  have hh := Rated.prod s (F:=fun i z => if i ∈ T then seriesPoly d (z i) else 1 - z i ^ d)
    (A:=fun i => (1+P*ρ^d) * (if i ∈ E then loss Q d else 1) * (if i ∈ T then a else 1))
    (fun i _ => h.vertex E T i)
  apply hh.mono
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,
    prod_ite_mem s E (fun _ => loss Q d),prod_ite_mem s T (fun _ => a),prod_const,prod_const]
  have hl := zero_le_one.trans h.loss_ge
  have ha := zero_le_one.trans h.hi
  have he := h.lo
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h.base hs).trans h.precision) (by positivity))
    (pow_le_pow_right₀ h.hi (card_le_card inter_subset_right)) (by positivity) (by positivity)

theorem Tune.residual (h : Tune P Q ρ d n a u e) (hs : s.card ≤ n) (E : Finset ι) :
    Rated E P Q ρ (fun z => 1 - mark d s ∅ z) (e * u ^ (s ∩ E).card) := by
  by_cases h0 : (s ∩ E).card = 0
  · have hh : ∀ i ∈ s, i ∉ E := fun i hi hg =>
      (notMem_empty i) (card_eq_zero.mp h0 ▸ mem_inter.mpr ⟨hi,hg⟩)
    simp only [h0,pow_zero,mul_one,mark_none]
    apply (Rated.near_prod s (F:=fun i z => z i ^ d) (A:=fun _ => P*ρ^d)
      (fun i hi => Rated.safe (hh i hi) d)).mono
    rw [prod_const]
    linarith only [(pow_le_pow_right₀ h.base hs).trans h.precision]
  apply (Rated.one.sub (h.strip hs E ∅)).mono
  rw [card_empty,pow_zero,mul_one]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hx : 1 ≤ loss Q d ^ j.succ := one_le_pow₀ h.loss_ge
  rw [hj]
  calc
    _ ≤ 3 * loss Q d ^ j.succ := by nlinarith [h.eps]
    _ ≤ e * u ^ j.succ := by
      rw [pow_succ',pow_succ',← mul_assoc,← mul_assoc]
      have hl := zero_le_one.trans h.loss_ge
      exact mul_le_mul h.width (pow_le_pow_left₀ hl h.loss_le j) (by positivity)
        (mul_nonneg h.lo.le (zero_le_one.trans h.charge))

end Hubbard.Trig

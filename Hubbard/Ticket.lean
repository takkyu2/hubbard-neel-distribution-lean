module

public import Hubbard.SkipLines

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

/-- A truncated normalization avoids meromorphic coefficients. Increasing
the degree h changes the normalization defect but not the coefficient bound. -/
def ticket (d r h : ℕ) (L : ℕ → Finset ι) (j : ℕ) (T : Finset ι) (z : ι → ℂ) :=
  seriesPoly h (skipped d L r z) * attempt d L j T z

def remaining (d r h : ℕ) (L : ℕ → Finset ι) (z : ι → ℂ) := skipped d L r z ^ h

theorem ticket_sum (d r h : ℕ) (L : ℕ → Finset ι) (z : ι → ℂ) :
    (∑ j ∈ range r, ticket d r h L j ∅ z) = 1 - remaining d r h L z := by
  simp only [ticket,← mul_sum,attempts,seriesPoly_id,remaining]

theorem ticket_cancel (hs : i ∈ L j) (ht : i ∉ T) (d r h : ℕ) (z : ι → ℂ) :
    ticket d r h L j (insert i T) z * (1-z i) = ticket d r h L j T z := by
  simp only [ticket,attempt]
  rw [mul_assoc, mul_right_comm,mark_insert hs ht]

theorem ticket_step {l : ι} (hi : i ∈ L j) (hl : l ∈ L j) (hil : i ≠ l)
    (d r h : ℕ) (z x : ι → ℂ) :
    ticket d r h L j {l} z * x l - ticket d r h L j {i} z * x i =
      ticket d r h L j {i,l} z * ((1-z i)*x l - (1-z l)*x i) := by
  have hh := mark_step hi hl hil d z x
  simp only [ticket,attempt]
  linear_combination seriesPoly h (skipped d L r z) * skipped d L j z * hh

structure Ready (P Q ρ : ℝ) (d n : ℕ) (a u e : ℝ) (count K : ℕ) : Prop extends
    Tune P Q ρ d n a u e where
  stop : e^count * u^(2*K) ≤ 1/2

theorem Ready.remainder (hu : Ready P Q ρ d n a u e r K) (hl : Strips L r n) (h : ℕ) :
    Robust K P Q ρ (remaining d r h L) ((1/2)^h) :=
  fun _ hE => ((hu.toTune.skips hl le_rfl hE).mono hu.stop).pow h

def limitCost (a u : ℝ) (K : ℕ) := 4 * a^2 * u^(3*K)

theorem Ready.absorb (hu : Ready P Q ρ d n a u e r K) (hl : Strips L r n)
    (hj : j < r) (ht : T.card ≤ 2) (h : ℕ) :
    Robust K P Q ρ (ticket d r h L j T) (limitCost a u K) := by
  intro E hE
  have hr := (hu.toTune.skips hl le_rfl hE).mono hu.stop
  have hc := Rated.geom (by norm_num) (by norm_num) hr h
  have hh := hu.toTune.offer hl hj hE ht
  exact (hc.mul hh).mono (by unfold limitCost; exact le_of_eq (by ring))

theorem Ready.later (hu : Ready P Q ρ d n a u e r K) (hl : Strips L r n)
    (hj : j < r) (hj' : 0 < j) (h : ℕ) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ ρ) :
    ‖ticket d r h L j ∅ z‖ ≤ 4*e := by
  have he : (∅ : Finset ι).card ≤ K := Nat.zero_le _
  have hc := Rated.geom (by norm_num) (by norm_num)
    ((hu.toTune.skips hl le_rfl he).mono hu.stop) h
  have hb := hu.toTune.strip (hl.short j hj) (∅ : Finset ι) ∅
  have hs := hu.toTune.skips hl hj.le (le_refl (∅ : Finset ι).card)
  refine ((hc.mul (hb.mul hs)).point hu.p (fun i _ => hz i) (by simp)).trans ?_
  simp only [inter_empty,card_empty,pow_zero,mul_one,mul_zero]
  have hv := pow_le_of_le_one hu.lo.le hu.eps hj'.ne'
  have hh := hu.eps
  norm_num
  nlinarith [pow_nonneg hu.lo.le j]

end Hubbard.Trig

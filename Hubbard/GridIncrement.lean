module

public import Hubbard.TranslatedGrid

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}
variable {n e S : ℕ} {l : κ → Site L}
open Tile
def weight (U : Finset κ) (S : ℕ) := U.card*(S:ℝ)^2
def probBound (U : Finset κ) (S : ℕ) (τ : ℝ) :=
  (S:ℝ)^2 * Real.exp (-(U.card*(S:ℝ)*τ^2/960000000))

def gap (S j : ℕ) (x : Y) (f : Y → ℝ) :=
  ∑ v ∈ grid S, |block (walk x v) j f - block x (2*S) f|

def totalGap (S j : ℕ) (U : Finset κ) (z : κ → Y) (f : Y → ℝ) :=
  ∑ q ∈ U, gap S j (z q) f

def sumInc (U : Finset κ) (z y : κ → Y) (j : ℕ) (f : Y → ℝ) :=
  ∑ q ∈ U, increment (z q) (y q) j f

theorem totalGap_last (S : ℕ) (U : Finset κ) (z : κ → Y) (f : Y → ℝ) :
    totalGap S S U z f = ∑ p ∈ grid S, sumInc U z (fun q => walk (z q) p) S f := by
  simp only [totalGap,gap,sumInc,increment]
  rw [sum_comm]

theorem totalGap_step (n j : ℕ) (U : Finset κ) (z : κ → Y) (f : Y → ℝ) :
    totalGap (n*(2*j)) j U z f ≤ totalGap (n*(2*j)) (2*j) U z f +
      ∑ p ∈ grid (2*j), sumInc (U ×ˢ grid n) (starts z (2*j) p) (starts z (2*j) p) j f := by
  simp only [totalGap,gap,sumInc,starts,sum_product]
  rw [sum_comm (s:=grid (2*j)),← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [grid_split n (2*j),grid_split n (2*j),← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  rw [add_comm]
  exact abs_sub_le _ _ _

theorem grid_union {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : Index → A → ℝ} (hn : ∀ p ∈ grid n, μ.real {x | d ≤ f p x} ≤ b) :
    μ.real {x | (n:ℝ)^2 * d < ∑ p ∈ grid n, f p x} ≤ (n:ℝ)^2 * b := by
  let E (p : Index) := {x | d ≤ f p x}
  have hu : {x | (n:ℝ)^2 * d < ∑ p ∈ grid n, f p x} ⊆ ⋃ p ∈ grid n, E p := by
    intro x hx
    by_contra h
    have ht (p : Index) (hp : p ∈ grid n) : f p x ≤ d :=
      le_of_not_ge fun hr => h (Set.mem_iUnion₂.mpr ⟨p,hp,hr⟩)
    simp only [Set.mem_ofPred_eq] at hx
    apply (not_lt_of_ge _ hx)
    apply (sum_le_card_nsmul _ _ _ ht).trans_eq
    rw [nsmul_eq_mul,grid_size,Nat.cast_pow]
  refine (measureReal_mono hu (measure_ne_top μ _)).trans
    ((measureReal_biUnion_finset_le (grid n) E).trans ?_)
  apply (sum_le_card_nsmul _ _ _ hn).trans_eq
  rw [nsmul_eq_mul,grid_size,Nat.cast_pow]

def Increments (T : ℕ) (μ : Measure (Space Y)) (a : Mixed.V3) : Prop :=
  ∀ {ι κ : Type} {F : Finset ι} {x : ι → Y} {U : Finset κ} {z y : κ → Y} {j : ℕ}
    {τ : ℝ}, Blocks F T x U z j →
    (∀ q ∈ U, points (y q) j ⊆ points (z q) (2*j)) →
    0 < τ → τ ≤ 1 → 480000000 ≤ (j:ℝ)*τ^2 →
    cutoff * F.card * (Real.log T)^2 ≤ U.card*τ^2 →
    μ.real {r | U.card*τ ≤ sumInc U z y j (obs a r)} ≤
      Real.exp (-(U.card*(j:ℝ)*τ^2/480000000))

theorem controls (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ha : Direction a) (hT : 4 ≤ T) (hb : T ≤ B) (hL : 12*B ≤ L+3)
    (ht : 0 < t) (hu : 0 < u) (hr : t/u ≤ margin B)
    (hg : Ground (squareBox he) ω t u ψ) :
    Increments T (outcomes (squareBox he) ω ψ p) a :=
  fun h hs hτ hτ' hj hbig => h.increments hs hp hm ha hT hb hL ht hu hr hg hτ hτ' hj hbig

variable {μ : Measure (Space (Site L))} [IsProbabilityMeasure μ]

theorem Increments.last (h : Increments T μ a) (hU : Blocks F T x U z S)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hj : 480000000 ≤ (S:ℝ)*τ^2)
    (hbig : cutoff * F.card * (Real.log T)^2 ≤ U.card*τ^2) :
    μ.real {r | weight U S * τ < totalGap S S U z (obs a r)} ≤ probBound U S τ := by
  have hh (p : Index) (hp : p ∈ grid S) := h (y:=fun q => walk (z q) p) hU
    (fun q _ => walk_shift _ _ (by rw [in_grid] at hp;omega)) hτ hτ' hj hbig
  simp only [totalGap_last,show weight U S * τ = (S:ℝ)^2 * (U.card*τ) by unfold weight;ring]
  rw [probBound]
  apply (grid_union (μ:=μ) (f:=fun p r => sumInc U z (fun q => walk (z q) p) S (obs a r)) hh).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp]
  linarith only [show 0 ≤ U.card*(S:ℝ)*τ^2 by positivity]

theorem weight_shift (U : Finset κ) (j n : ℕ) (τ : ℝ) :
    weight U (n*(2*j)) * τ = ((2*j:ℕ):ℝ)^2 * ((U ×ˢ grid n).card*τ) := by
  rw [weight,card_product,grid_size]
  push_cast
  ring

theorem split_price (U : Finset κ) (hj : 0 < j) (hn : 0 < n) (τ : ℝ) :
    ((2*j:ℕ):ℝ)^2 * Real.exp (-((U ×ˢ grid n).card*(j:ℝ)*τ^2/480000000)) ≤
      probBound U (n*(2*j)) τ := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  unfold probBound
  apply mul_le_mul _ _ (Real.exp_pos _).le (sq_nonneg _)
  · exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (Nat.le_mul_of_pos_left (2*j) hn)) _
  rw [Real.exp_le_exp,card_product,grid_size]
  push_cast
  have h : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ U.card*(j:ℝ)*τ^2 by positivity)]

theorem Increments.step (h : Increments T μ a) (hL : T ≤ L+3)
    (hU : Blocks F T x U z (n*(2*j))) (hj : 0 < j)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hs : 480000000 ≤ (j:ℝ)*τ^2)
    (hbig : cutoff * F.card * (Real.log T)^2 ≤ U.card*τ^2) :
    μ.real {r | totalGap (n*(2*j)) (2*j) U z (obs a r) + weight U (n*(2*j))*τ <
      totalGap (n*(2*j)) j U z (obs a r)} ≤ probBound U (n*(2*j)) τ := by
  have hn : 0 < n := Nat.pos_of_mul_pos_right hU.side
  have hc : (U.card:ℝ) ≤ (U ×ˢ grid n).card := by
    rw [card_product,grid_size]
    exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos hn 2)
  let f := fun p r => sumInc (U ×ˢ grid n) (starts z (2*j) p) (starts z (2*j) p) j (obs a r)
  have hh (p : Index) (hp : p ∈ grid (2*j)) :=
    h (y:=starts z (2*j) p) (hU.partition hj hL hp) (fun _ _ => points_mono _ (by omega))
      hτ hτ' hs (hbig.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg τ)))
  have hb := (grid_union (f:=f) hh).trans (split_price U hj hn τ)
  rw [weight_shift]
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans hb
  intro r hr
  exact lt_of_add_lt_add_left (lt_of_lt_of_le hr (totalGap_step n j U z (obs a r)))

end Signal
end Hubbard

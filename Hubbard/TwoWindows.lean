module

public import Hubbard.PeriodicWindows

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
variable {μ : Measure (Space (Site L))} [IsProbabilityMeasure μ]
  {i k : ℕ}
variable {N : ℕ} {hN : N+3 ≤ L+3} {r : Space (Site L)}
open Seed

def variation (S j : ℕ) (x : Y) (r : Space Y) := ∑ i : Fin 3, gap S j x (spin r i)

theorem gap_nn (S j : ℕ) (x : Y) (f : Y → ℝ) : 0 ≤ gap S j x f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem variation_nn (S j : ℕ) (x : Y) (r : Space Y) : 0 ≤ variation S j x r :=
  sum_nonneg fun _ _ => gap_nn ..

theorem blockSq_bound (x : Y) (hj : 0 < j) (hl : j ≤ L+3) (r : Space Y) :
    blockSq x j r ≤ 27/4 := by
  have hh i := pow_le_pow_left₀ (abs_nonneg _) (block_bound (spin_bound r i) x hj hl) 2
  simp only [sq_abs] at hh
  exact (sum_le_card_nsmul univ _ _ fun i _ => hh i).trans_eq
    (by norm_num [nsmul_eq_mul])

theorem sq_gap {v w : ℝ} (hv : |v| ≤ 3/2) (hw : |w| ≤ 3/2) :
    v^2 ≤ w^2 + 3*|v-w| := by
  have hh : |v+w| ≤ 3 := (abs_add_le _ _).trans
    ((add_le_add hv hw).trans_eq (by norm_num))
  have h := (le_abs_self ((v+w)*(v-w))).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hh (abs_nonneg _)))
  linarith only [h]

theorem squares_gap (x : Y) (hj : 0 < j) (hs : j ≤ S) (hL : 2*S ≤ L+3)
    (r : Space Y) :
    (∑ p ∈ grid S, blockSq (walk x p) j r) ≤
      (S:ℝ)^2 * blockSq x (2*S) r + 3 * variation S j x r := by
  have hh (p : Index) (i : Fin 3) :=
    sq_gap (block_bound (spin_bound r i) (walk x p) hj (by omega))
      (block_bound (spin_bound r i) x (by omega : 0 < 2*S) hL)
  refine (sum_le_sum (s:=grid S) fun p _ => sum_le_sum (s:=univ)
    fun i _ => hh p i).trans_eq ?_
  simp only [sum_add_distrib,sum_const,grid_size,nsmul_eq_mul,Nat.cast_pow,
    ← mul_sum,blockSq,variation,gap]
  rw [sum_comm (s:=grid S)]

theorem read_gap (x : Y) (hN : N+3 ≤ L+3)
    (hj : 0 < j) (hs : j ≤ N+3) (hL : 2*(N+3) ≤ L+3)
    (r : Space Y) :
    squareRead (boxF j) x hN r ≤
      XY.volume N * blockSq x (2*(N+3)) r + 3 * variation (N+3) j x r +
        (9/2)*((N:ℝ)+3)*j := by
  refine (squareRead_upper x hN hj hs r).trans (add_le_add_left ?_ _)
  simpa only [XY.volume_eq,Nat.cast_add,Nat.cast_ofNat] using squares_gap x hj hs hL r

variable {v η : ℝ}

def Steady (S e : ℕ) (v η : ℝ) (x : Y) (r : Space Y) : Prop :=
  v ≤ blockSq x (2*S) r ∧ variation S e x r ≤ η*(S:ℝ)^2

theorem unstable (hs : 0 < S) (hL : 2*S ≤ L+3)
    (hv : 0 ≤ v) (hη : 0 < η) {x : Y} (h : ¬ Steady S e v η x r) :
    (S:ℝ)^2 * blockSq x (2*S) r ≤ (S:ℝ)^2*v + 7/η * variation S e x r := by
  by_cases hh : v ≤ blockSq x (2*S) r
  · have ht : η*(S:ℝ)^2 < variation S e x r := lt_of_not_ge fun hx => h ⟨hh,hx⟩
    have hb : 7*(S:ℝ)^2 ≤ 7/η * variation S e x r :=
      (le_of_eq (by field_simp : 7*(S:ℝ)^2 = 7/η * (η*(S:ℝ)^2))).trans
        (mul_le_mul_of_nonneg_left ht.le (by positivity))
    have hc := blockSq_bound x (by omega : 0 < 2*S) hL r
    exact (mul_le_mul_of_nonneg_left (show blockSq x (2*S) r ≤ 7 by linarith)
      (sq_nonneg _)).trans (by rw [mul_comm]; exact hb.trans (le_add_of_nonneg_left (by positivity)))
  exact (mul_le_mul_of_nonneg_left (le_of_not_ge hh) (sq_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (variation_nn ..)))

def totalVar (S j : ℕ) (U : Finset κ) (z : κ → Y) (r : Space Y) :=
  ∑ q ∈ U, variation S j (z q) r

theorem totalVar_eq (S j : ℕ) (U : Finset κ) (z : κ → Y) (r : Space Y) :
    totalVar S j U z r = ∑ i, totalGap S j U z (spin r i) := by
  unfold totalVar totalGap variation
  rw [sum_comm]

theorem failed_cost (hN : N+3 ≤ L+3) (hS : S = N+3) (hj : 0 < j) (hs : j ≤ S)
    (hL : 2*S ≤ L+3) (hv : 0 ≤ v) (hη : 0 < η)
    (hf : ∀ q ∈ U, ¬ Steady S e v η (z q) r) :
    countRead (boxF j) U z hN r ≤
      weight U S * (v + (9/2)*j/S) +
      7/η * totalVar S e U z r + 3*totalVar S j U z r := by
  have h₀ : 0 < (S:ℝ) := by exact_mod_cast hj.trans_le hs
  have hvol : XY.volume N = (S:ℝ)^2 := by rw [XY.volume_eq,hS]; push_cast;rfl
  have hh (q : κ) (hq : q ∈ U) :
      squareRead (boxF j) (z q) hN r ≤
        (S:ℝ)^2*v + 7/η * variation S e (z q) r + 3*variation S j (z q) r +
          (9/2)*S*j := by
    have ht := read_gap (z q) hN hj (by omega) (by omega) r
    rw [hvol,← hS,show (N:ℝ)+3 = S by rw [hS];push_cast;rfl] at ht
    linarith only [ht,unstable (hj.trans_le hs) hL hv hη (hf q hq)]
  apply (sum_le_sum hh).trans_eq
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,totalVar,weight]
  field_simp
  ring

theorem failed_bound {w σ ρ : ℝ} (hN : N+3 ≤ L+3) (hS : S = N+3)
    (hj : 0 < j) (hs : j ≤ S) (hL : 2*S ≤ L+3) (hv : 0 ≤ v) (hη : 0 < η)
    (hw : v + (9/2)*j/S + 7/η * ρ + 3*σ ≤ w)
    (hf : ∀ q ∈ U, ¬ Steady S e v η (z q) r)
    (hb : totalVar S j U z r ≤ weight U S * σ)
    (hg : totalVar S e U z r ≤ weight U S * ρ) :
    countRead (boxF j) U z hN r ≤ w * (U.card * XY.volume N) := by
  have hw' : w * (U.card * XY.volume N) = w * weight U S := by
    rw [weight,hS,XY.volume_eq]
    push_cast
    rfl
  rw [hw']
  have nn : 0 ≤ weight U S := by unfold weight;positivity
  linarith only [failed_cost hN hS hj hs hL hv hη hf,
    mul_le_mul_of_nonneg_right hw nn,mul_le_mul_of_nonneg_left hg (by positivity :
      0 ≤ 7/η),hb]

end Signal
end Hubbard

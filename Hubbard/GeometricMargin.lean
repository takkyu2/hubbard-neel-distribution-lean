module

public import Hubbard.ConditionalControl

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave
open LocalTurn.Tile hiding grid
open XY hiding single energy term Near grid
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}

open Flux

variable {T U V : Rule} {he : Even (L+3)}

variable {W : Rule} {z₁ : Site L}

variable {S : ℕ → Rule} {φ : ℕ → ℝ} {j₀ j₁ j₂ : ℕ}

variable {M₀ : Mesh} {X : Type} {W₀ : Finset X} {g₀ : X → Site L}
  {P₀ : Site L → Prop} {d₀ : ℕ}

variable {A : Stage} {B₁ : Allowance} {Z G : Finset (Site L)} {v₁ : Plane}

variable {sh : ℕ × Signal.Index} {M₁ M₂ M₃ : Finset (ℕ × Signal.Index)}

open Cascade
variable [Fintype ι] {O : ι → Site L} {i₀ : ι} {u₀ : ι × Label}

variable {d₁ : Deck A B₁ O q} {z₂ : Issue A ι}

open MeasureTheory
variable {μ ν : Measure (Space (Site L))}

open Counts
variable {κ : Type} {W₁ : Finset κ} {a₁ : κ → Site L} {ev : κ → Set (Space (Site L))}


/-- Width weighted by the recursive price. Its sum is dominated by
the largest width uniformly in the number of levels. -/
def scaled (j : ℕ) := powR (logEdge j) (1/5)

theorem scaled_pos (j : ℕ) : 0 < scaled j := exp_pos _

theorem logEdge_next (j : ℕ) : logEdge (j+1) = logEdge j+log 2 := by
  rw [logEdge,logEdge,pow_succ,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity)
    (by norm_num)]

theorem scaled_gain (j : ℕ) : 11/10 * scaled j ≤ scaled (j+1) := by
  have ht : (11:ℝ)/10 ≤ exp (1/5*log 2) := by
    have hs : exp (1/5*log 2)^5 = 2 := by
      rw [← exp_nat_mul]
      norm_num [← mul_assoc,exp_log (by norm_num : (0:ℝ) < 2)]
    exact le_of_pow_le_pow_left₀ (by norm_num : (5:ℕ) ≠ 0) (exp_pos _).le
      (by rw [hs];norm_num)
  rw [scaled,scaled,logEdge_next,powR,powR,add_comm (logEdge j),mul_add,exp_add]
  exact mul_le_mul_of_nonneg_right ht (exp_pos _).le

theorem scaled_sum (k : ℕ) : ∑ j ∈ range (k+1), scaled j ≤ 11*scaled k := by
  induction k with
  | zero => simp;linarith only [scaled_pos 0]
  | succ k ih =>
    rw [sum_range_succ]
    linarith only [ih,scaled_gain k]

theorem scaled_power (j : ℕ) : scaled j ^ 5 = ((2^j:ℕ):ℝ) := by
  rw [scaled,powR,← exp_nat_mul,← exp_edge]
  congr 1
  push_cast
  ring

theorem scaled_at (j : ℕ) : costAt j * scaled j = ((2^j:ℕ):ℝ) := by
  rw [costAt,scaled,← powR_add,powR,← exp_edge]
  congr 1
  ring

def Margin (A : Stage) (j d : ℕ) := A.n^((d+1)*5) * 2^j ≤ A.D

theorem Margin.power (h : Margin A j n) :
    (A.n:ℝ)^(n+1)*scaled j ≤ scaled A.rank := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (scaled_pos _).le
  rw [mul_pow,scaled_power,scaled_power,← pow_mul]
  exact_mod_cast h

theorem Margin.total (h : Margin A j n) (hn : Large A.n) (F : Finset ℕ)
    (hf : ∀ i ∈ F, i ≤ j) :
    12100*((packing:ℝ)+1)*(A.n:ℝ)^n * (∑ i ∈ F, scaled i) ≤ 11*scaled A.rank := by
  have hp : 12100*((packing:ℝ)+1) ≤ A.n := by
    have hv : (2:ℝ)^200 ≤ A.n := by exact_mod_cast hn
    exact le_trans (by norm_num [packing,priceFactor]) hv
  have ht := (sum_le_sum_of_subset_of_nonneg
    (show F ⊆ range (j+1) from fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hf _ hi)))
    (fun i _ _ => (scaled_pos i).le)).trans (scaled_sum j)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity)) ht
    (sum_nonneg (fun i _ => (scaled_pos i).le)) (by positivity)).trans ?_
  rw [← pow_succ']
  linarith only [h.power]

def lineRate (A : Stage) (k : ℝ) (i : ℕ) :=
  (k*costAt A.rank)*(11*((packing:ℝ)+1))*scaled i

theorem Margin.rate (h : Margin A j n) (hn : Large A.n) (F : Finset ℕ)
    (hf : ∀ i ∈ F, i ≤ j) (hk : 0 ≤ x) :
    (A.n:ℝ)^n * (∑ i ∈ F, lineRate A x i) ≤ x*A.D/100 := by
  have hp := mul_le_mul_of_nonneg_left (h.total hn F hf)
    (mul_nonneg hk (show 0 ≤ costAt A.rank from (exp_pos _).le))
  rw [show (A.D:ℝ) = costAt A.rank * scaled A.rank from (scaled_at A.rank).symm]
  simp only [lineRate,← mul_sum]
  linarith only [hp]

end Hubbard.Compass

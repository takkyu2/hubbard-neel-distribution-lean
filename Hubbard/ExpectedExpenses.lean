module

public import Hubbard.LineAccounting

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


theorem Children.expected_length [Nonempty ι] [IsProbabilityMeasure ν]
    (h : Children A O μ) (g : Calibrated A L) (hs : Separate A O) (v : TailBudget A)
    (hd : Bias.Dominated μ ν (targetCost A (Fintype.card ι))) (hj : j ∈ band A) :
    Integrable (lengthAt A O j) ν ∧
      (∫ r, lengthAt A O j r ∂ν) ≤ lineRate A (Fintype.card ι) j := by
  have hf := hs.middle_samples g.geom hj
  have hm := hf.meas g
  refine ⟨(integrable_count ν hm).const_mul _,?_⟩
  simp only [lengthAt]
  rw [integral_const_mul,count_integral ν hm]
  exact hf.tilted h g v (g.geom.third.trans (mem_Icc.mp hj).1) (v.layer_size ι j) hd

theorem Children.expected_bill [Nonempty ι] [IsProbabilityMeasure ν]
    (h : Children A O μ) (g : Calibrated A L) (hs : Separate A O) (v : TailBudget A)
    (hd : Bias.Dominated μ ν (targetCost A (Fintype.card ι)))
    (hk : k ≤ A.top) (hm : Margin A k n) :
    Integrable (chargeTo A O k n) ν ∧
    (∫ r, chargeTo A O k n r ∂ν) ≤ (Fintype.card ι:ℝ)*A.D/100 := by
  have hh (i : ℕ) (hi : i ∈ Icc A.middle k) :=
    h.expected_length g hs v hd (show i ∈ band A from mem_Icc.mpr
      ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hk⟩)
  have hf (i) (hi) := (hh i hi).1
  refine ⟨(integrable_finsetSum _ hf).const_mul _,?_⟩
  simp only [chargeTo]
  rw [integral_const_mul,integral_finsetSum _ hf]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (hh i hi).2)
    (by positivity : 0 ≤ (A.n:ℝ)^n)).trans
    (hm.rate g.geom.large _ (fun _ hi => (mem_Icc.mp hi).2) (Nat.cast_nonneg _))

theorem damage_price (g : Geometry A L) :
    200*(A.n:ℝ)^6 ≤ exp (A.gap/2) := by
  have hh : (200:ℝ) ≤ A.n := by exact_mod_cast g.large.hundred
  have ht : (400:ℝ) ≤ (A.n:ℝ)^2 := by nlinarith
  have hw := mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith : 0 ≤ (A.n:ℝ)) 6)
  have hl := pow_le_pow_right₀ g.large.real_one (show 8 ≤ 70 by decide)
  unfold Stage.gap
  linarith only [hw,hl,add_one_le_exp ((A.n:ℝ)^70/2)]

def damageCost (A : Stage) (O : ι → Site L) (R : Space (Site L)) :=
  (A.n:ℝ)^6 * Counts.count (cells (board A O)) (A.damaged O) R

theorem damage_rate (g : Geometry A L) (hk : 0 ≤ x) :
    (A.n:ℝ)^6 * (2*(x*exp (2*A.x-A.gap/2))) ≤ x*(A.D:ℝ)^2/100 := by
  rw [exp_sub,show exp (2*A.x) = (A.D:ℝ)^2 by rw [two_mul,exp_add,A.exp,sq]]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (damage_price g)
    (mul_nonneg hk (sq_nonneg (A.D:ℝ)))]

theorem Watching.expected_damage [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Watching A O μ) (g : Geometry A L) (hr : Room A)
    (hd : Bias.Dominated μ ν (targetCost A (Fintype.card ι))) :
    Integrable (damageCost A O) ν ∧
    (∫ r, damageCost A O r ∂ν) ≤ (Fintype.card ι:ℝ)*(A.D:ℝ)^2/100 := by
  have hv := h.damaged (fun _ => Subset.refl _) (by norm_num : (1:ℝ) ≤ 2)
    ((board_cap g O).trans (mul_le_mul_of_nonneg_left hr.spread (Nat.cast_nonneg _)))
  have hx := (Watch.Family.gap h).huge.nn
  obtain ⟨hi,he⟩ := hv.count (tilt_bigger hx (Nat.cast_nonneg _) hd)
  refine ⟨hi.const_mul _,?_⟩
  simp only [damageCost]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (A.n:ℝ)^6)).trans
    (damage_rate g (Nat.cast_nonneg _))

end Hubbard.Compass

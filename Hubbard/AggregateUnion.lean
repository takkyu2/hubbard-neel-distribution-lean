module

public import Hubbard.ElectronicLayout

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

variable [DecidableEq ι]


def overall (A : Stage) (B₁ : Allowance) (O : ι → Site L) : Set (Space (Site L)) :=
  ⋃ q ∈ palette A, ⋃ d : Deck A B₁ O q, aggregateEvent d

def targetCost (A : Stage) (k : ℝ) := k*powR A.x (8/10)

theorem in_overall (g : StageReady A B₁ L)
    (hl : ∀ i, ¬A.output R (O i))
    (hh : Fintype.card ι ≤ 2*(readyParents A O R).card) : R ∈ overall A B₁ O := by
  obtain ⟨q,hq,d,hd⟩ := common_test g.budget g.range g.fund hl hh
  exact Set.mem_iUnion₂.mpr ⟨q,hq,Set.mem_iUnion.mpr ⟨d,hd⟩⟩

theorem Children.meas [Nonempty ι] [IsProbabilityMeasure μ] (hc : Children A O μ)
    (g : StageReady A B₁ L) (hs : Separate A O) (he : Even (L+3)) :
    MeasurableSet (overall A B₁ O) :=
  Finset.measurableSet_biUnion (palette A) (fun _ _ => MeasurableSet.iUnion
    (fun d => (hc.valid g hs he d).meas))

structure ChoiceBound (A : Stage) : Prop where
  palette : ((Compass.palette A).card:ℝ) ≤ exp (powR A.x (8/10))
  ticket : (ticketLimit A:ℝ) ≤ exp (powR A.x (8/10))

theorem AggregateBound.union (h : AggregateBound A B₁ O μ)
    (u : ChoiceBound A) [Nonempty ι] :
    μ.real (overall A B₁ O) ≤
      exp (2*targetCost A (Fintype.card ι) - Fintype.card ι*powR A.x (8001/10000)) := by
  let k := Fintype.card ι
  let w := powR A.x (8/10)
  let b := exp (-(k*powR A.x (8001/10000)))
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Fintype.card_pos (α:=ι)
  have hl : ((palette A).card:ℝ) ≤ exp (k*w) :=
    u.palette.trans (exp_le_exp.mpr (le_mul_of_one_le_left (Cascade.pos ..).le hk))
  have hs (q) (hq : q ∈ palette A) :
      μ.real (⋃ d : Deck A B₁ O q, aggregateEvent d) ≤ exp (k*w)*b := by
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_sum (s:=univ)
      (fun d _ => h q hq d)).trans ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [exp_nat_mul]
    apply le_trans (Nat.cast_le.mpr (deck_count A B₁ O q))
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) u.ticket _
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum hs).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hl (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans ?_
  unfold w k targetCost
  rw [← exp_add,← exp_add]
  apply le_of_eq
  congr 1
  ring

theorem AggregateBound.drop [Nonempty ι] (h : AggregateBound A B₁ O μ)
    (u : ChoiceBound A) (hx : Huge A.x) (hm : MeasurableSet (overall A B₁ O))
    (hd : Bias.Dominated μ ν (targetCost A (Fintype.card ι))) :
    ν.real (overall A B₁ O) ≤ 1/4 := by
  let k : ℝ := Fintype.card ι
  have hk : 1 ≤ k := by unfold k;exact_mod_cast Fintype.card_pos (α:=ι)
  have hw : 1 ≤ powR A.x (8/10) := one_le_exp_iff.mpr (mul_nonneg (by norm_num) hx.nn)
  have hg : 10 ≤ powR A.x (1/10000) := le_trans (by norm_num) hx.slack
  have ha : 1 ≤ targetCost A k := one_le_mul_of_one_le_of_one_le hk hw
  have hh : 10 * targetCost A k ≤ k*powR A.x (8001/10000) := by
    rw [show (8001/10000:ℝ) = 1/10000+8/10 by norm_num,powR_add,targetCost,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (by linarith)) (by linarith)
  refine ((hd _ hm).trans (mul_le_mul_of_nonneg_left (h.union u) (exp_pos _).le)).trans ?_
  rw [← exp_add]
  refine le_trans (b:=exp (-3)) (exp_le_exp.mpr ?_) ?_
  · change targetCost A k + (2*targetCost A k - k*powR A.x (8001/10000)) ≤ -3
    linarith only [ha,hh]
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (3:ℝ)])

end Hubbard.Compass

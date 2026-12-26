module

public import Hubbard.ExpenseLower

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


theorem Children.expense_bound [Nonempty ι] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : Children A O μ) (g : Prepared A B₁ L) (hs : Separate A O)
    (hd : Bias.Dominated μ ν (targetCost A (Fintype.card ι))) :
    Integrable (expense A O) ν ∧
    (∫ r, expense A O r ∂ν) ≤ (Fintype.card ι:ℝ)*(A.D:ℝ)^2/2/2 := by
  have t := g.stage
  have v := t.scan.tails
  have a := t.range.cal
  obtain ⟨h₁,he⟩ := h.expected_bill a hs v hd le_rfl g.top
  obtain ⟨h₂,hf⟩ := h.expected_bill a hs v hd a.geom.last g.fine
  obtain ⟨h₃,hg⟩ := (h.watch t.scan t.range hs).expected_damage a.geom t.room hd
  have hb : Integrable (fun r => chargeTo A O A.top 24 r + chargeTo A O A.fine 540 r) ν :=
    h₁.add h₂
  have hi := hb.const_mul (A.D:ℝ)
  refine ⟨hi.add h₃,?_⟩
  simp only [expense]
  rw [integral_add hi h₃,integral_const_mul,integral_add h₁ h₂]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add he hf) (Nat.cast_nonneg (α:=ℝ) A.D),
    hg,show 0 ≤ (Fintype.card ι:ℝ)*(A.D:ℝ)^2 by positivity]

def parentEvent (A : Stage) (O : ι → Site L) :=
  Counts.joint univ (fun i => bad A.target A.F A.C A.gate (A.width A.rank) A.D (O i))

theorem Geometry.side (g : Geometry A L) : Weave.side A.n ≤ A.D := by
  have h₁ := g.Ltop (g.mid.trans g.last)
  have h₂ := g.span
  omega

theorem parent_meas (hr : RangeFit A L) (O : ι → Site L) :
    MeasurableSet (parentEvent A O) := by
  have hh := hr.cal.geom
  apply Finset.measurableSet_biInter
  intro i _
  exact failure_meas (fields_sensor A.F hr.cal.nonneg (O i) hh.large hh.side hh.width).cont _ _

theorem parent_failure (h : R ∈ parentEvent A O) : ∀ i, ¬A.output R (O i) := by
  intro i
  have he := Set.mem_iInter₂.mp h i (mem_univ _)
  exact failure_subset _ _ _ he

theorem parent_bound [Nonempty ι] [DecidableEq ι] [IsProbabilityMeasure μ]
    (he : Even (L+3)) (g : Prepared A B₁ L) (hs : Separate A O)
    (hc : Children A O μ) (h : AggregateBound A B₁ O μ) :
    μ.real (parentEvent A O) ≤ exp (-(targetCost A (Fintype.card ι))) := by
  have hr := g.stage.range
  have hg := hr.cal.geom
  have hm := hc.meas g.stage hs he
  have hp : 0 < (A.D:ℝ) := by exact_mod_cast A.D_pos
  have hk : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  refine violation_estimate (g:=expense A O) (b:=(Fintype.card ι:ℝ)*(A.D:ℝ)^2/2)
    (parent_meas hr O) hm (by positivity) ?_ (expense_nn hg O) ?_
  · intro r hr hn
    exact expense_large hg fun he => hn (in_overall g.stage (parent_failure hr) he)
  intro ν hν hd
  exact ⟨h.drop g.count g.stage.scan.tails.volume.huge hm hd,hc.expense_bound g hs hd⟩

end Hubbard.Compass

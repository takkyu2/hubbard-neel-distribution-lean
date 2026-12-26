module

public import Hubbard.ActualWatches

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


def arrangement (d₁ : Deck A B₁ O q) : Flux.Layout L A.n A.D ι (Issue A ι) where
  Q := domain d₁
  G := readout d₁
  p := q
  c := A.c
  C := A.C
  S := macroSet A O
  B := 1
  Z := island d₁
  D := barrier A O
  J := owned A
  Y := sensorSet A O
  q := sizeOfTile A
  T := intermediate A ι
  w := lengthLog A
  score := charge d₁
  events := flagged A O
  price := tariff A
  poor := affected (A.damaged O)
  exceptional := affected (A.exception O)

/-- All data for one parent exponent. The children and the electron state
are deliberately *not* assumptions of this scalar condition. -/
structure StageReady (A : Stage) (B₁ : Allowance) (L : ℕ) : Prop where
  fund : Funded A L B₁
  range : RangeFit A L
  budget : Budget A B₁ L
  scan : ScanBudget A
  room : Room A

theorem Children.valid [Nonempty ι] [IsProbabilityMeasure μ] (h : Children A O μ)
    (g : StageReady A B₁ L) (hs : Separate A O) (he : Even (L+3)) (d₁ : Deck A B₁ O q) :
    (arrangement d₁).Valid he μ A.x (Fintype.card ι) (threshold A (Fintype.card ι)) := by
  have hf := g.fund
  have hg := hf.geom
  have hv := g.scan.tails.volume
  have hp := g.room.rate
  exact ⟨hs.plots hv hg d₁,hf.clip,deck_rate A,hp.priced hg d₁,
    fun i => kept_lot (d₁ i),fun z _ => sensor_inside hg _ _,fun _ hz => hv.tile_upper hz,
    barrier_area hg hv,hs.scores hv g.range.cal he d₁,h.decisions g.scan.tails g.range.cal hs d₁,
    mul_le_mul_of_nonneg_left g.room.gate (Nat.cast_nonneg _),
    fun _ _ _ hn => deck_safe g.range hf hn,
    (h.watch g.scan g.range hs).restored g.room hf d₁⟩

/-- Fixed-parameter estimate, uniform in positions and in the records
that will subsequently be tested against the layout. -/
def AggregateBound (A : Stage) (B₁ : Allowance) (O : ι → Site L)
    (μ : Measure (Space (Site L))) :=
  ∀ q ∈ palette A, ∀ d₁ : Deck A B₁ O q,
    μ.real (aggregateEvent d₁) ≤ exp (-(Fintype.card ι * powR A.x (8001/10000)))

theorem layoutBound_at {ρ : ProbabilityMeasure Axis} (hp : Mixed.Uniform ρ)
    (hm : MeasurePreserving opposite (ref ρ) (ref ρ)) :
    ∀ᶠ x : ℝ in atTop, ∀ {A : Stage} {L : ℕ} {B₁ : Allowance} {t u : ℝ}
      (he : Even (L+3)), A.x = x → StageReady A B₁ L →
      0 < u → 0 < t/u → t/u ≤ 1 →
      ∀ {φ : Electron.Ket (Site L)}, Electron.Ground (squareBox he) (spinOrder _) t u φ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (O : ι → Site L), Separate A O →
        let μ := outcomes (squareBox he) (spinOrder _) φ ρ
        Children A O μ → AggregateBound A B₁ O μ := by
  filter_upwards [layout_bound hp hm] with x hv
  intro A L B₁ t u he hx g hu ht ht' φ hg ι _ _ _ O hs μ hc q _ d₁
  letI : IsProbabilityMeasure μ := prob_outcomes (squareBox he) (spinOrder _) φ hp hg.1
  subst x
  have hf := g.fund
  have hl := hf.geom.log
  have hh : logSize A.n A.x := ⟨hl.1,by
    rw [show (A.n:ℝ)^101 = A.n*(A.n:ℝ)^100 by ring]
    have he : (2:ℝ)^101 ≤ A.n := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 101 ≤ 200)).trans
        hf.geom.large
    exact hl.2.trans (mul_le_mul_of_nonneg_right he (by positivity))⟩
  exact hv he hh hf.geom.length hu ht ht' hg (arrangement d₁) hf.model (hc.valid g hs he d₁)

end Hubbard.Compass

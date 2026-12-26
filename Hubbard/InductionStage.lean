module

public import Hubbard.SparseArray

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave LocalTurn.Tile
open XY hiding single energy term Near grid
variable {L s k j l K H : ℕ} {o y₀ z₀ i : Site L} {C : ℝ} {R R' : Space (Site L)}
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



/-- Data of one induction step. All widths below are binary exponents. -/
structure Stage where
  rank : ℕ
  bottom : ℕ
  primary : ℕ
  bridge : ℕ
  middle : ℕ
  splitAt : ℕ
  fine : ℕ
  top : ℕ
  F : Finset Plane
  c : ℝ
  C : ℝ
  h : ℝ
  target : Rule
  strict : ℕ → Rule
  slack : ℕ → ℝ
  width : ℕ → ℝ

namespace Stage

def D (A : Stage) := 2^A.rank
def x (A : Stage) := log (A.D:ℝ)
def n (A : Stage) := A.target.mesh
def child (A : Stage) (i : ℕ) := (A.strict i).relax (A.slack i)
def gate (A : Stage) := A.h/16
def radius (A : Stage) := A.h/32
def loss (A : Stage) (i : ℕ) (o : Site L) :=
  bad (A.strict i) A.F A.C A.gate (A.width i) (2^i) o
def cloud (A : Stage) (R : Space (Site L)) (i : ℕ) (o : Site L) :=
  AtLevel A.child A.F A.C A.radius R i o
def steps (A : Stage) (R : Space (Site L)) (k l : ℕ) (o : Site L) :=
  Tower A.child A.F A.C A.radius R k l o
def smallClear (A : Stage) (R : Space (Site L)) (o : Site L) :=
  OpenAt A.child A.F A.C A.radius R A.n A.bottom A.bridge o
def sparse (A : Stage) (R : Space (Site L)) (o : Site L) :=
  Few A.child A.F A.C A.radius R A.x A.n A.bottom A.bridge o
def output (A : Stage) (R : Space (Site L)) (o : Site L) :=
  Good A.target A.F A.C A.gate R A.D o
end Stage



/-- The bottom powers, the two signed-test cutoffs and the upper
patch widths are kept separate. -/
structure Geometry (A : Stage) (L : ℕ) : Prop where
  order : A.bottom ≤ A.primary
  second : A.primary ≤ A.bridge
  third : A.bridge ≤ A.middle
  fourth : A.middle ≤ A.splitAt
  fifth : A.splitAt ≤ A.fine
  last : A.fine ≤ A.top
  child : A.top < A.rank
  size : 64*A.D ≤ L+3
  large : Large A.n
  log : TightLog A.n A.x
  low : A.n^98 = 2^A.bottom
  high : (2*A.n)^98 = 2^A.primary
  span : 1+2*side A.n ≤ 2*2^A.bridge
  many : A.bridge < A.n
  length : side A.n ≤ L+3

variable {A : Stage}

theorem Geometry.width (g : Geometry A L) : A.D ≤ L+3 := by have := g.size;omega

theorem Geometry.mesh (g : Geometry A L) (hj : j = A.n ∨ j = 2*A.n) :
    Between A.n j ∧ ∃ t, A.bottom ≤ t ∧ t ≤ A.primary ∧ j^98 = 2^t := by
  rcases hj with rfl|rfl
  · exact ⟨Weave.reflexive _,_,le_rfl,g.order,g.low⟩
  exact ⟨meshAt_between A.n true,_,g.order,le_rfl,g.high⟩



structure Allowance where
  φ : ℕ → ℝ
  α : ℝ
  d : ℝ
  η : ℝ
  ε : ℝ
  β : ℝ
  m : ℝ
  δ : ℝ
  σ : ℝ
  ρ : ℝ
  decay : ℝ
  labels : ℕ
  rounds : ℕ

variable {B₁ : Allowance}

structure Funded (A : Stage) (L : ℕ) (B₁ : Allowance) : Prop where
  geom : Geometry A L
  cone : Cone A.c A.h
  clip : Levels A.n A.c A.C
  model : UniformMesh A.c B₁.decay A.n 100
  band : TopBand L A.child B₁.φ A.radius B₁.α B₁.ε A.bottom A.fine A.top
  root : (A.child A.top).tol ≤ A.radius/32
  grid : centerCost B₁.labels B₁.rounds B₁.ε ≤ B₁.d
  center : B₁.d ≤ B₁.η
  cost : B₁.d + fee (A.child A.bridge) + (B₁.φ A.fine-B₁.φ A.bottom) +
    reserve B₁.α (A.child A.fine) ≤ B₁.β
  budget : B₁.β ≤ A.radius/16
  input : B₁.β ≤ B₁.σ
  seed : (A.child A.top).seed = true → B₁.β ≤ B₁.η
  long : B₁.ρ ≤ (A.child A.primary).base
  visible : ∀ i, A.bottom ≤ i → i ≤ A.primary → 2*A.c ≤ (A.child i).base
  resolution : 2/(((2*A.n:ℕ):ℝ)^100) ≤ B₁.η
  osc : 0 ≤ A.target.osc
  promo : Promotion L A.target (A.child A.top) A.D A.top A.C
    B₁.m A.h B₁.σ B₁.δ B₁.ρ B₁.η



theorem Geometry.mid (g : Geometry A L) : A.bridge ≤ A.fine :=
  g.third.trans (g.fourth.trans g.fifth)

theorem Funded.drift (H : Funded A L B₁) : B₁.d ≤ B₁.β := by
  have hi := H.geom.order.trans H.geom.second
  have hj := H.geom.mid
  have hk := H.geom.last
  have hb := H.band.band
  linarith only [H.cost,(hb.sound _ hi (hj.trans hk)).fee,
    hb.flow le_rfl hk (hi.trans hj),(reserve_limit hb.nn (A.child A.fine)).1]

theorem Funded.positive (H : Funded A L B₁) : 0 ≤ A.h := H.promo.pres.size


end Hubbard.Compass

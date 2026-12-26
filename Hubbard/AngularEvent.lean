module

public import Hubbard.PlotSizes
public import Hubbard.SignedEvent

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal
variable {n L l j k d : ℕ} {z o : Site L} {s t : Signal.Index} {W : Finset (Site L)}
open Weave
variable {p : Plane} {r r' : Space (Site L)} {i : Site L}
variable {c σ : ℝ} {m N : ℕ} {R P E : Finset (Site L)} {α : Probe W n l}
  {x : ℝ} {he : Even (L+3)} {F : W → Space (Site L) → ℝ}
open Fermion
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Finset (Site L)}
    {Z : ι → Finset (Site L)} {D : ι → κ → Finset (Site L)} {π : Config κ}
open Cascade
variable {G : ∀ i, Probe (Q i) n l} {J : ι → Finset κ} {price : κ → ℝ}
  {score : κ → Space (Site L) → ℝ} {F : Label Q → Space (Site L) → ℝ}
  {P E : ι → Finset (Site L)}
variable {μ : Measure (Space (Site L))} {T : Finset κ} {w : κ → ℝ} {d k : ℝ}
  {P E : Space (Site L) → ι → Finset (Site L)}
variable {S : Finset (Site L)} {B₀ : ℕ}
variable {Y : κ → Finset (Site L)} {q : κ → ℝ}
variable [DecidableEq κ] {events : κ → Set (Space (Site L))}

theorem Plots.control (h : Plots Q n l x k S B₀) (hn : Large n) (hx : logSize n x)
    (hs : Scores (squareBox he) x Y q score) (hL : Weave.side n ≤ L+3)
    (hd : Decisions μ x k T w score events) (hc : Levels n c C)
    (hF : Tested he n F (routes G) p x c)
    (hw : ∀ j ∈ univ \ T, powR x (188/100) ≤ q j)
    (hY : ∀ j ∈ univ \ T, Y j ⊆ S) :
    Controls (squareBox he) (fun z => (routes G z).sites) F S Y (Cascade.inverse q)
      (tilt x (aggregate G p C x) (coarse T score)) (logits x score)
      (contact n B₀) (basic x) 1 (small x) (major n) :=
  hs.controls hd hY hw (aggregate_slope hc hn hx h.width he h.active h.degree G p)
    (aggregate_cont G p C x) ((h.mult G).overlap h.low hL)
    ((hx.contact hn h.high).relax hs.huge.nn (by norm_num)) hF.supported

/-- All choices are made before sampling the record. I and K index
parents and decisions, respectively. -/
structure Layout (L n l : ℕ) (I K : Type) where
  Q : I → Finset (Site L)
  G : ∀ i, Probe (Q i) n l
  p : Plane
  c : ℝ
  C : ℝ
  S : Finset (Site L)
  B : ℕ
  Z : I → Finset (Site L)
  D : I → K → Finset (Site L)
  J : I → Finset K
  Y : K → Finset (Site L)
  q : K → ℝ
  T : Finset K
  w : K → ℝ
  score : K → Space (Site L) → ℝ
  events : K → Set (Space (Site L))
  price : K → ℝ
  poor : Space (Site L) → I → Finset (Site L)
  exceptional : Space (Site L) → I → Finset (Site L)

def Layout.test (A : Layout L n l ι κ) (x : ℝ) := aggregate A.G A.p A.C x

def Layout.demand (A : Layout L n l ι κ) (x d : ℝ) : Set (Space (Site L)) :=
  {r | coarse A.T A.score r = 0 ∧ d ≤ A.test x r}

structure Layout.Valid (A : Layout L n l ι κ) (he : Even (L+3))
    (μ : Measure (Space (Site L))) (x k d : ℝ) : Prop where
  plots : Plots A.Q n l x k A.S A.B
  levels : Levels n A.c A.C
  tariff : Tariff A.price A.w A.T x
  cost : Priced A.G A.D A.C x A.J A.price
  initial : ∀ i, A.Z i ⊆ A.Q i
  covers : ∀ j ∈ univ \ A.T, A.Y j ⊆ A.S
  coarse_width : ∀ j ∈ univ \ A.T, powR x (188/100) ≤ A.q j
  areas : ∀ j, A.q j < powR x (floorExp 0) →
      (∑ i, ((A.D i j).card:ℝ)) ≤ powR x (1/1000) * A.q j
  scores : Scores (squareBox he) x A.Y A.q A.score
  decisions : Decisions μ x k A.T A.w A.score A.events
  threshold : k * powR x (-1/10000) ≤ d
  safe : ∀ r π i, noticed (A.J i) A.score π r →
    Retained (A.G i) A.p A.c r (survive (A.Z i) (A.D i) univ π) (A.poor r i) (A.exceptional r i)
  error : Remains μ x k d (rest A.G A.Z A.C A.poor A.exceptional)

theorem Layout.Valid.meas {A : Layout L n l ι κ} (h : Layout.Valid A he μ x k d) :
    MeasurableSet (A.demand x d) :=
  (isClosed_eq h.decisions.penalty.1 continuous_const).measurableSet.inter
    (isClosed_le continuous_const (aggregate_cont _ _ _ _)).measurableSet

theorem layout_bound {μ : ProbabilityMeasure Axis} (hp : Mixed.Uniform μ)
    (hm : MeasurePreserving opposite (ref μ) (ref μ)) :
    ∀ᶠ x : ℝ in atTop, ∀ {L n l : ℕ} {t u k d σ : ℝ} {m : ℕ} (he : Even (L+3)),
    logSize n x → Weave.side n ≤ L+3 → 0 < u → 0 < t/u → t/u ≤ 1 →
    ∀ {φ : Ket (Site L)}, Electron.Ground (squareBox he) (spinOrder _) t u φ →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (A : Layout L n l ι κ), UniformMesh A.c σ n m →
      let ρ := outcomes (squareBox he) (spinOrder _) φ μ
      Layout.Valid A he ρ x k d → ρ.real (A.demand x d) ≤
        Real.exp (-(k * powR x (8001/10000))) := by
  filter_upwards [signed_event hp hm tiny_pos tiny_le] with x hv
  intro L n l t u k d σ m he hx hL hu ht ht' φ hg ι κ _ _ _ _ A hm ρ h
  have hn := hm.high
  obtain ⟨F,hF⟩ := hm.family he hL hx A.p (routes A.G)
  have hz := h.plots.sizes hn hx h.scores A.Z h.areas
  have hc := h.plots.control hn hx h.scores hL h.decisions h.levels hF h.coarse_width h.covers
  have hr : Recovery ρ x k d A.T A.w A.score (labels A.Q A.Z) (barriers A.Q A.D)
      F (A.test x) A.price (rest A.G A.Z A.C A.poor A.exceptional) := by
    refine ⟨h.tariff,?_,h.error⟩
    intro r π
    rw [Layout.test,aggregate,mul_div_cancel₀ _ (Real.exp_pos x).ne']
    exact h.cost.estimate h.levels hm hL hF h.initial (h.safe r π)
  have hb : ∀ r, A.test x r ≤ k * powR x (1/10000) := by
    rw [h.plots.parents]
    exact aggregate_bound A.G A.p h.levels.nonneg
      (fun i => h.levels.scale hn hx h.plots.width (h.plots.per i))
  exact hv he hn hx hn.accept hL h.plots.high hu ht ht' hg (h.plots.mult A.G) hF hc hz
    h.decisions hr h.threshold (aggregate_cont _ _ _ _) hb h.meas (fun _ hr => hr.1)
    (fun _ hr => hr.2)

end Hubbard.Flux

module

public import Hubbard.ActualRestoration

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


def costAt (j : ℕ) := powR (logEdge j) (8/10)

def needed (A : Stage) (k : ℝ) (j : ℕ) := k*powR (A.x-logEdge j) (8/10)

/-- The induction input only concerns separated families near the given parents.
There is no restriction on the relative rates at which size and coupling vary. -/
def Children (A : Stage) (O : ι → Site L) (μ : Measure (Space (Site L))) : Prop :=
  ∀ j, A.bottom ≤ j → j ≤ A.top → ∀ {κ : Type} (F : Finset κ) (a : κ → Site L),
    (∀ t ∈ F, ∃ i, Flux.Near (64*A.D) (O i) (a t)) →
    Flux.Spaced F a (1024*2^j) → needed A (Fintype.card ι) j ≤ F.card →
      μ.real (joint F (fun t => A.loss j (a t))) ≤ exp (-(F.card*costAt j))

structure Samples (A : Stage) (O : ι → Site L) (j : ℕ) (W : Finset κ)
    (a : κ → Site L) (ev : κ → Set (Space (Site L))) : Prop where
  low : A.bottom ≤ j
  high : j ≤ A.top
  free : Scattered W a (2^j)
  near : ∀ t ∈ W, ∃ i, Flux.Near (64*A.D) (O i) (a t)
  events : ∀ t ∈ W, ev t = A.loss j (a t)

theorem logEdge_nn (j : ℕ) : 0 ≤ logEdge j :=
  log_nonneg (by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=j)))

theorem logEdge_le (hj : j ≤ A.rank) : logEdge j ≤ A.x := by
  rw [← exp_le_exp,exp_edge,A.exp]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj)

theorem logEdge_inj : Function.Injective logEdge := by
  intro i j he
  have h := congrArg exp he
  rw [exp_edge,exp_edge,Nat.cast_inj] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h

omit [Fintype ι] in
theorem Samples.pack (h : Samples A O j W₁ a₁ ev) (g : Geometry A L) :
    Packable W₁ (fun F => Flux.Spaced F a₁ (1024*2^j)) packing :=
  h.free.pack (by positivity) ((g.Ltop h.high).trans g.width) _

omit [Fintype ι] in
theorem Samples.meas (h : Samples A O j W₁ a₁ ev) (g : Calibrated A L) :
    ∀ t ∈ W₁, MeasurableSet (ev t) := by
  intro t ht
  rw [h.events _ ht]
  exact g.meas h.low h.high _

theorem Samples.tail (h : Samples A O j W₁ a₁ ev) (hc : Children A O μ)
    (hn : needed A (Fintype.card ι) j ≤ n) :
    Tail μ W₁ ev (fun F => Flux.Spaced F a₁ (1024*2^j)) n (costAt j) := by
  intro F hF hs hf
  have he : joint F ev = joint F (fun t => A.loss j (a₁ t)) := by
    unfold Counts.joint
    exact Set.iInter_congr fun t => Set.iInter_congr fun ht => h.events t (hF ht)
  rw [he]
  exact hc j h.low h.high F a₁ (fun _ ht => h.near _ (hF ht)) hs
    (hn.trans (Nat.cast_le.mpr hf))

theorem needed_quota {k : ℝ} (hk : 0 ≤ k) (hj : j ≤ A.rank) :
    needed A k j ≤ quotaN A.x k (logEdge j) := by
  apply le_trans _ (Nat.le_ceil _)
  exact mul_le_mul_of_nonneg_left (powR_mono (sub_nonneg.mpr (logEdge_le hj)) (by norm_num)) hk

theorem Samples.input (h : Samples A O j W₁ a₁ ev) (g : Calibrated A L) (hc : Children A O μ)
    (ht : Bulk A.x (Fintype.card ι) W₁.card 3)
    (U : ι × Site L → Finset κ) :
    Watch.Input (⟨κ,W₁,ev,U,logEdge j,packing⟩ : Watch (Space (Site L)) (ι × Site L))
      μ A.x (Fintype.card ι) :=
  ⟨logEdge_nn _,ht,h.meas g,_,h.pack g.geom,
    h.tail hc (needed_quota (Nat.cast_nonneg _) (h.high.trans g.geom.child.le))⟩

theorem Samples.scale (h : Samples A O j W₁ a₁ ev) (g : Calibrated A L) (hc : Children A O μ)
    (ht : Bulk A.x (Fintype.card ι) W₁.card 3)
    (hu : logEdge j ≤ 94/100*A.x) (hl : 2*(3*A.x+1) ≤ costAt j)
    (hp : (packing:ℝ) ≤ Cascade.small A.x) :
    ScaleTail μ W₁ ev A.x (Fintype.card ι) (logEdge j) :=
  ⟨hu,hl,ht,h.meas g,_,_,h.pack g.geom,hp,
    h.tail hc (needed_quota (Nat.cast_nonneg _) (h.high.trans g.geom.child.le))⟩

end Hubbard.Compass

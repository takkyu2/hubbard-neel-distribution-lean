module

public import Hubbard.RuleBuffers

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}

set_option maxRecDepth 4096

structure Span (Q : Design) (r : ℕ) : Prop where
  tall : Tall r
  accurate : ∀ j, lowerRank r ≤ j → Accurate Q j

theorem span_at (Q : Design) : ∀ᶠ r : ℕ in atTop, Span Q r := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (accurate Q)
  filter_upwards [tall,lowerRank_top.eventually (eventually_ge_atTop n)] with r hr he
  exact ⟨hr,fun j hj => hn j (he.trans hj)⟩

theorem Span.regime (g : Span Q r) (hH : Enough H) (hl : 128*2^r ≤ L+3) :
    RangeFit (Q.stage H r) L := by
  have hg := g.tall.geometry Q H hl
  have ht := g.accurate _ (show lowerRank r ≤ capRank H r from hg.top)
  refine ⟨⟨hg,Q.cover,Q.C_pos.le,fun j hj _ => (g.accurate j hj).cushion hH,
    fun j hj _ => (g.accurate j hj).tall.large,
    fun j hj _ => (g.accurate j hj).tall.fits,?_⟩,hl⟩
  change 3/Q.m*(sensorWidth (capRank H r)/2) ≤ Q.h/4096
  linarith only [ht.angle hH,Q.narrow]

theorem Span.length (g : Span Q r) (hH : Enough H) (hj : lowerRank r ≤ j) :
    2*Q.m ≤ ((Q.stage H r).child j).base :=
  (g.accurate j hj).long hH

theorem Span.root (g : Span Q r) (hH : Enough H) :
    ((Q.stage H r).child (capRank H r)).tol ≤ (Q.stage H r).radius/32 := by
  have h := g.tall.order H
  exact (g.accurate (capRank H r) (by omega)).tol hH

def Design.maxTol (Q : Design) (H r : ℕ) : ℝ :=
  Q.amp H (lowerRank r) + slack (lowerRank r)

theorem Span.price (g : Span Q r) (hH : Enough H) (hj : lowerRank r ≤ j) :
    ((Q.stage H r).child j).tol ≤ Q.maxTol H r :=
  add_le_add (Q.decreasing hH hj) (slack_mono (g.accurate _ le_rfl).pos hj)

theorem Span.nonneg (g : Span Q r) (H : ℕ) : 0 ≤ Q.maxTol H r :=
  add_nonneg (Q.amp_pos H _).le (slack_pos (g.accurate _ le_rfl).pos).le

end Hubbard.Compass.Scaling

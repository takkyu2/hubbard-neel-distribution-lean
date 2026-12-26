module

public import Hubbard.RankPotential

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

def canopyError (H r : ℕ) : ℝ :=
  if thinRank r ≤ H then 12*slack (thinRank r)
  else 1000000*depth r*oscillation (thinRank r)

theorem Tall.fine (hr : Tall r) : 1 ≤ thinRank r := by
  have := hr.stretch;have := hr.two;omega

theorem Tall.canopy_pos (hr : Tall r) (H : ℕ) : 0 < canopyError H r := by
  have hp := slack_pos hr.fine
  have he := hp.trans_le (slack_le hr.fine)
  have hd : 0 < depth r := by have := hr.deep;omega
  unfold canopyError
  split <;> positivity

theorem Tall.swift (hr : Tall r) (H : ℕ) (Q : Design) (hi : thinRank r ≤ i)
    (hi' : i ≤ capRank H r) :
    fee ((Q.stage H r).child i) ≤ canopyError H r := by
  unfold capRank at hi'
  unfold canopyError
  split
  · rename_i he
    rw [ite_eq_left he] at hi'
    have hh := hi.antisymm hi'
    subst i
    simp only [fee,Stage.child,Design.stage,Design.rule,Rule.relax,
      decide_eq_true he,ite_eq_left he,ite_true]
    exact le_of_eq (by ring)
  apply (stage_fee Q H r (hr.fine.trans hi)).trans
  have hh : (200:ℝ) ≤ depth r := by exact_mod_cast hr.deep
  exact mul_le_mul (by linarith only [hh]) (oscillation_mono hr.fine hi)
    ((slack_pos (hr.fine.trans hi)).le.trans (slack_le (hr.fine.trans hi))) (by positivity)

theorem Tall.cheap (hr : Tall r) (H : ℕ) (Q : Design) (hi : thinRank r ≤ i)
    (hi' : i ≤ capRank H r) :
    credit (Q.stage H r).child potential (Q.maxTol H r) i -
      credit (Q.stage H r).child potential (Q.maxTol H r) (thinRank r) ≤
      canopyError H r := by
  by_cases he : thinRank r ≤ H
  · rw [capRank,ite_eq_left he] at hi'
    rw [hi.antisymm hi',sub_self]
    exact (hr.canopy_pos H).le
  have he' : ¬ i ≤ H := by omega
  have eq (k : ℕ) (hk : ¬ k ≤ H) :
      credit (Q.stage H r).child potential (Q.maxTol H r) k = potential k + Q.maxTol H r := by
    simp [credit,reserve,Stage.child,Design.stage,Design.rule,Rule.relax,hk]
  rw [eq i he',eq _ he,add_sub_add_right_eq_sub,canopyError,ite_eq_right he]
  apply (potential_span hr.fine hi).trans
  apply mul_le_mul_of_nonneg_right _ ((slack_pos hr.fine).le.trans (slack_le hr.fine))
  have := hr.order H
  have h : (i:ℝ) ≤ 3000*depth r + (thinRank r:ℝ) := by
    exact_mod_cast (show i ≤ 3000*depth r + thinRank r by unfold thinRank;omega)
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (depth r)]

theorem Span.upper (g : Span Q r) (hH : Enough H) (hl : 128*2^r ≤ L+3) :
    TopBand L (Q.stage H r).child potential (Q.h/32) (Q.maxTol H r) (canopyError H r)
      (lowerRank r) (thinRank r) (capRank H r) :=
  ⟨g.band hH hl,by have := g.tall.order H;omega,
    fun _ => g.tall.swift H Q,fun _ => g.tall.cheap H Q⟩

end Hubbard.Compass.Scaling

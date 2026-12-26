module

public import Hubbard.CellAccuracy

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

theorem Accurate.length (g : Accurate Q j) (hH : Enough H) :
    Q.goal + 9999*Q.amp H j ≤ (Q.rule H j).base - slack j := by
  change _ ≤ Q.base H j - _
  linarith only [Q.base_floor H j,g.pad hH]

theorem Accurate.long (g : Accurate Q j) (hH : Enough H) :
    2*Q.m ≤ (Q.rule H j).base-slack j := by
  linarith only [Q.margin,Q.pos,Q.amp_pos H j,g.length hH]

theorem Accurate.diam (g : Accurate Q j) (hH : Enough H) :
    0 ≤ (Q.rule H j).diam ∧ (Q.rule H j).diam ≤ 10*Q.amp H j := by
  simp only [Design.rule]
  split
  · exact ⟨(slack_pos g.pos).le,by linarith only [g.pad hH,Q.amp_pos H j]⟩
  exact ⟨by linarith only [Q.amp_pos H j],le_rfl⟩

theorem Accurate.width (g : Accurate Q j) : 0 < sensorWidth j := by
  have : 0 < (j:ℝ) := by exact_mod_cast g.pos
  unfold sensorWidth;positivity

theorem Accurate.angle (g : Accurate Q j) (hH : Enough H) :
    3/Q.m*sensorWidth j ≤ Q.h/1000000 := by
  linarith only [g.scale,g.width,g.gap hH,Q.narrow]

theorem Accurate.cushion (g : Accurate Q j) (hH : Enough H) :
    Cushion (Q.rule H j) (Q.h/16) Q.m (sensorWidth j) (slack j) := by
  refine ⟨Q.pos,by linarith only [Q.pos,g.long hH],g.width,?_,?_,?_⟩
  · linarith only [g.scale]
  · linarith only [g.angle hH,Q.narrow]
  linarith only [g.angle hH,Q.h_small,(g.diam hH).2,Q.amp_le H j,Q.tiny]

theorem Accurate.visible (g : Accurate Q j) (hH : Enough H) :
    (Q.atlas H).visible Q.goal j := by
  refine ⟨Q.m,slack j,g.cushion hH,?_⟩
  change Q.goal + 192*((Q.rule H j).diam + slack j) ≤ (Q.rule H j).base - slack j
  linarith only [g.length hH,(g.diam hH).2,g.pad hH,Q.amp_pos H j]

theorem Accurate.tol (g : Accurate Q j) (hH : Enough H) :
    ((Q.rule H j).relax (slack j)).tol ≤ Q.h/32/32 := by
  change Q.amp H j + slack j ≤ _
  linarith only [g.gap hH,Q.amp_le H j,Q.tiny,Q.narrow]

theorem Accurate.sound (g : Accurate Q j) (hH : Enough H) :
    Sound ((Q.rule H j).relax (slack j)) (Q.h/32) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le (by linarith only [Q.pos]) (g.long hH)
  · exact add_nonneg (g.diam hH).1 (slack_pos g.pos).le
  · change 3*((Q.rule H j).diam + slack j) ≤ Q.h/32/2
    linarith only [(g.diam hH).2,g.gap hH,Q.amp_le H j,Q.tiny,Q.narrow]
  · linarith only [Q.h_small]
  · exact add_nonneg (Q.amp_pos H j).le (slack_pos g.pos).le
  · exact (g.tol hH).trans (by linarith only [Q.narrow])
  exact add_nonneg ((slack_pos g.pos).le.trans (slack_le g.pos)) (slack_pos g.pos).le

end Hubbard.Compass.Scaling

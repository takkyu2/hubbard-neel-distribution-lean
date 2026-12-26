module

public import Hubbard.ScaleDesign

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}


def slack (j : ℕ) : ℝ := 1/(j:ℝ)^120
def sensorWidth (j : ℕ) : ℝ := 1/(j:ℝ)^130
def oscillation (j : ℕ) : ℝ := 1/(j:ℝ)^4

def Design.amp (Q : Design) (H j : ℕ) := amplitude Q.m Q.t H j
def Design.base (Q : Design) (H j : ℕ) := Q.goal + 10000/Q.m * Q.amp H j
def Design.rule (Q : Design) (H j : ℕ) : Rule where
  mesh := mesh j
  seed := decide (j ≤ H)
  base := Q.base H j
  diam := if j ≤ H then slack j else 10 * Q.amp H j
  tol := Q.amp H j
  osc := oscillation j

def Design.atlas (Q : Design) (H : ℕ) : Atlas :=
  ⟨Q.F,Q.h,Q.C,Q.rule H,sensorWidth⟩

def Design.stage (Q : Design) (H r : ℕ) : Stage where
  rank := r
  bottom := lowerRank r
  primary := mainRank r
  bridge := bridgeRank r
  middle := midRank r
  splitAt := splitRank r
  fine := thinRank r
  top := capRank H r
  F := Q.F
  c := Q.m
  C := Q.C
  h := Q.h
  target := Q.rule H r
  strict := Q.rule H
  slack := slack
  width := sensorWidth

theorem Design.amp_pos (Q : Design) (H j : ℕ) : 0 < Q.amp H j :=
  (amplitude_bounds Q.pos Q.unit Q.error H j).1

theorem Design.amp_le (Q : Design) (H j : ℕ) : Q.amp H j ≤ Q.t :=
  (amplitude_bounds Q.pos Q.unit Q.error H j).2

theorem Design.decreasing (Q : Design) (hH : Enough H) : Antitone (Q.amp H) :=
  amplitude_mono Q.pos Q.unit Q.error hH

theorem Design.base_floor (Q : Design) (H j : ℕ) :
    Q.goal + 10000*Q.amp H j ≤ Q.base H j := by
  unfold Design.base
  gcongr
  · exact (Q.amp_pos _ _).le
  exact (le_div_iff₀ Q.pos).mpr (by linarith only [Q.unit])

theorem Design.base_upper (Q : Design) (H j : ℕ) : Q.base H j ≤ Q.ceiling := by
  have := Q.pos
  exact le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Q.amp_le H j) (by positivity : 0 ≤ 10000/Q.m)) _) Q.lead

theorem Design.simple (Q : Design) (N H : ℕ) :
    SimpleSeeds (Q.atlas H) Q.ceiling N H := by
  intro j _ hj
  exact ⟨decide_eq_true hj,Q.base_upper H j,by simp [Design.atlas,Design.rule,hj,slack]⟩

theorem mainSide (r : ℕ) : (2*mesh r)^98 = 2^(mainRank r) := by
  rw [show 2*mesh r = 2^(depth r+1) by rw [mesh,pow_succ,mul_comm],
    ← pow_mul,mainRank,mul_comm]

theorem Tall.fits (hr : Tall r) : side (mesh r) ≤ 2^r := by
  rw [side,mesh_pow]
  apply Nat.pow_le_pow_right (by decide)
  have := hr.enough
  omega

theorem bridge_span (r : ℕ) :
    1+2*side (mesh r) ≤ 2*2^(bridgeRank r) := by
  rw [side,mesh_pow,bridgeRank,pow_succ]
  have hp : 0 < (2:ℕ)^(170*depth r) := by positivity
  omega

theorem Tall.geometry (hr : Tall r) (Q : Design) (H : ℕ) (hl : 128*2^r ≤ L+3) :
    Geometry (Q.stage H r) L := by
  obtain ⟨a,b,c,d,e,f,g⟩ := hr.order H
  exact ⟨a,b,c,d,e,f,g,show 64*2^r ≤ L+3 by omega,hr.large,tight hr.two,mesh_pow r _,
    mainSide r,bridge_span r,hr.span,hr.fits.trans (by omega)⟩

theorem Tall.links (hr : Tall r) (Q : Design) (H : ℕ) :
    Matches ((Q.stage H r).child (capRank H r)) (Q.rule H r) := by
  have h := hr.order H
  have := hr.stretch
  exact mesh_close (r:=r) (i:=capRank H r) (by omega) (by omega)

end Hubbard.Compass.Scaling

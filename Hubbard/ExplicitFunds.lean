module

public import Hubbard.CellAllowance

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

def Design.sigma (Q : Design) (H r : ℕ) := (1+Q.m/16)*Q.amp H r
def Design.delta (Q : Design) (H r : ℕ) := Q.m*Q.sigma H r/100
def Design.beta (Q : Design) (H r : ℕ) :=
  allowance r + reserve (Q.maxTol H r) ((Q.stage H r).child (thinRank r))

def Design.funds (Q : Design) (H r : ℕ) : Allowance where
  φ := potential
  α := Q.maxTol H r
  d := allowance r/4
  η := allowance r
  ε := canopyError H r
  β := Q.beta H r
  m := Q.m
  δ := Q.delta H r
  σ := Q.sigma H r
  ρ := Q.base H (mainRank r)-slack (mainRank r)
  decay := Q.decay
  labels := labels H r
  rounds := mesh r^385

theorem Tall.budget (hr : Tall r) (Q : Design) (H : ℕ) (hl : 128*2^r ≤ L+3) :
    Budget (Q.stage H r) (Q.funds H r) L :=
  ⟨⟨hr.geometry Q H hl,le_rfl,pow_pos (mesh_pos _) _⟩,Or.inr le_rfl,hr.space⟩

theorem Tall.seed (hr : Tall r) (Q : Design) (H : ℕ)
    (he : ((Q.stage H r).child (capRank H r)).seed = true) :
    Q.beta H r ≤ allowance r := by
  have h := hr.order H
  have ht : capRank H r ≤ H := of_decide_eq_true he
  have hf : thinRank r ≤ H := by omega
  simp [Design.beta,reserve,Stage.child,Design.stage,Design.rule,Rule.relax,hf]

theorem Tall.margin_top (hr : Tall r) (Q : Design) (H : ℕ) :
    Margin (Q.stage H r) (capRank H r) 24 := by
  change mesh r^125 * 2^(capRank H r) ≤ 2^r
  rw [mesh_pow,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := hr.enough
  unfold capRank thinRank nearRank
  split <;> omega

theorem Tall.margin_fine (hr : Tall r) (Q : Design) (H : ℕ) :
    Margin (Q.stage H r) (thinRank r) 540 := by
  change mesh r^2705 * 2^(thinRank r) ≤ 2^r
  rw [mesh_pow,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := hr.enough
  unfold thinRank
  omega

theorem Design.sigma_bounds (Q : Design) (H r : ℕ) :
    Q.amp H r ≤ Q.sigma H r ∧ Q.sigma H r ≤ 2*Q.amp H r := by
  have he := mul_le_mul_of_nonneg_right Q.unit (Q.amp_pos H r).le
  have hp := mul_pos Q.pos (Q.amp_pos H r)
  unfold Design.sigma
  constructor <;> linarith only [he,hp,Q.amp_pos H r]

theorem Design.sigma_pos (Q : Design) (H r : ℕ) : 0 < Q.sigma H r :=
  (Q.amp_pos H r).trans_le (Q.sigma_bounds H r).1

theorem Design.sigma_cap (Q : Design) (H r : ℕ) : Q.sigma H r ≤ Q.h*Q.m/500000 := by
  linarith only [(Q.sigma_bounds H r).2,Q.amp_le H r,Q.small]

theorem Design.sigma_small (Q : Design) (H r : ℕ) : Q.sigma H r ≤ Q.h/32/16 := by
  linarith only [Q.sigma_cap H r,mul_le_mul_of_nonneg_left Q.unit Q.narrow.le,Q.narrow]

theorem Design.precision (Q : Design) (H r : ℕ) :
    Precision Q.m Q.h (Q.sigma H r) (Q.delta H r) :=
  ⟨Q.pos,Q.unit,Q.narrow.le,Q.cone,(Q.sigma_pos H r).le,
    by linarith only [Q.sigma_cap H r,mul_pos Q.narrow Q.pos],le_rfl⟩

theorem Design.improve (Q : Design) (H r : ℕ) : 51*Q.sigma H r/Q.m ≤ Q.h/32 := by
  rw [div_le_iff₀ Q.pos]
  linarith only [Q.sigma_cap H r,mul_pos Q.narrow Q.pos]

theorem Design.reward (Q : Design) (H r : ℕ) :
    (1-Q.m/8)*Q.sigma H r ≤ Q.amp H r := by
  rw [Design.sigma,← mul_assoc]
  apply mul_le_of_le_one_left (Q.amp_pos _ _).le
  nlinarith only [Q.pos,sq_nonneg Q.m]

end Hubbard.Compass.Scaling

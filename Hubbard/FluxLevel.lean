module

public import Hubbard.FluxScore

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

def Probe.region (W : Finset (Site L)) (n : ℕ) := W.biUnion fun z => points z (side n)

theorem Probe.score_dep (P : Probe W n l) (p : Plane) (C : ℝ) (h : Large n) :
    DependsOn (P.score p C) (region W n) := by
  intro u v he
  have hh (j : ℕ) (hj : Between n j) (z : Site L) (hz : z ∈ W) :
      chart p C u j z = chart p C v j z := by
    have hw : (model j).width ≤ side n := by
      apply (hj.width h).trans
      rw [side,show n^170 = n*n^169 from pow_succ' n 169]
      exact Nat.mul_le_mul_right _ (le_trans (by norm_num) h.hundred)
    exact (model j).angle_dep p z C fun q hq =>
      he q (mem_biUnion.mpr ⟨z,hz,points_mono z hw hq⟩)
  unfold score value pairing
  refine congrArg (· / (l:ℝ)) (sum_congr rfl fun z hz => ?_)
  by_cases h' : shift P.offset z ∈ W
  · rw [hh _ P.lo z hz,hh _ P.hi _ h']
  rw [P.flow.support z hz h',zero_mul,zero_mul]

def Probe.edge (P : Probe W n l) (z : W) : Edge n L :=
  ⟨z,0,P.offset,P.left,P.right,P.weight z,by simp,P.short,P.lo,P.hi,P.flow.unit _ z.property⟩

theorem Probe.edge_delta (P : Probe W n l) (p : Plane) (r : Space (Site L)) (z : W) :
    (P.edge z).delta p r = P.weight z *
      (shortAngle P.right p (shift P.offset z) r - shortAngle P.left p z r) := by
  have hh : walk (z:Site L) 0 = z := congrFun shift_zero _
  simp only [edge,Edge.delta,hh,shift]

variable {c σ : ℝ} {m : ℕ}

def fine (p : Plane) (c : ℝ) (r : Space (Site L)) (j : ℕ) (z : Site L) :=
  (model j).pure p z c r

def broad (p : Plane) (r : Space (Site L)) (j : ℕ) (z : Site L) :=
  shortAngle j p z r

structure Levels (n : ℕ) (c C : ℝ) : Prop where
  pos : 0 < c
  lower : 8/c + 1 ≤ C
  upper : C ≤ Real.exp ((n:ℝ)^63)

theorem Levels.gap (h : Levels n c C) (hm : UniformMesh c σ n m) (hj : Between n j) :
    8/c + (model j).drift c (Real.exp (-(j:ℝ))) ≤ C := by
  apply le_trans _ h.lower
  have hv := one_le_pow₀ (hj.large hm.high).real_one (n:=m)
  exact add_le_add le_rfl ((hm.drift j hj.1).trans
    ((div_le_iff₀ (zero_lt_one.trans_le hv)).mpr (by linarith)))

theorem Levels.agree (h : Levels n c C) (hm : UniformMesh c σ n m) (hj : Between n j)
    (hL : side n ≤ L+3) (hp : fine p c r j z) :
    chart p C r j z = broad p r j z := by
  have hi := (hj.place hm.high (s:=0) (by simp) hL).inside z
  rw [show walk z 0 = z from congrFun shift_zero _] at hi
  have he := Calibrated.pure (hm.cert _ hj.1) hi hp (h.gap hm hj)
  exact (he C le_rfl).trans (he _ (h.upper.trans (Real.exp_le_exp.mpr
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj.1) _)))).symm

end Hubbard.Flux

module

public import Hubbard.UniformMesh

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}
variable {o z : Site L} {p : Plane} {he : Even (L+3)} {s t : Signal.Index}
  {w : Space (Site L)}

/-- A signed displacement between two meshes in the same elementary cell. -/
structure Edge (n L : ℕ) where
  o : Site L
  src : Signal.Index
  dst : Signal.Index
  j : ℕ
  k : ℕ
  amount : ℝ
  src_le : src.1 ≤ 1 ∧ src.2 ≤ 1
  dst_le : dst.1 ≤ 1 ∧ dst.2 ≤ 1
  hj : Between n j
  hk : Between n k
  size : |amount| ≤ 1

def Edge.sites (d : Edge n L) := points d.o (side n)

def Edge.accepts (d : Edge n L) (p : Plane) (c : ℝ) (w : Space (Site L)) :=
  meets d.j p (walk d.o d.src) c w ∧ meets d.k p (walk d.o d.dst) c w

def Edge.delta (d : Edge n L) (p : Plane) (w : Space (Site L)) :=
  d.amount * (shortAngle d.k p (walk d.o d.dst) w - shortAngle d.j p (walk d.o d.src) w)

def Edge.symbol (d : Edge n L) (he : Even (L+3)) (p : Plane) (x c : ℝ)
    (N : ℕ) (F : Space (Site L) → ℝ) :=
  GridTest (squareBox he) p.axis d.sites (pathSize n) N (x^((-86:ℝ)/100)) (x^((109:ℝ)/100))
    (major n) F ∧
  (∀ w, |F w| ≤ major n) ∧
  ∀ w, d.accepts p c w → |d.delta p w - F w| ≤ exp (-((n:ℝ)^102))

theorem Edge.angle_bound (hj : Between n j) (h : Large n) (p : Plane) (z : Site L)
    (w : Space (Site L)) : |shortAngle j p z w| ≤ major n :=
  (cut_abs (exp_pos _).le _).trans (exp_le_exp.mpr (hj.real_pow h (by norm_num : 63 ≤ 200)))

theorem Edge.bound (d : Edge n L) (h : Large n) (p : Plane) (w : Space (Site L)) :
    |d.delta p w| ≤ 2*major n := by
  rw [delta,abs_mul,two_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) d.size).trans
  exact (abs_sub _ _).trans (add_le_add (angle_bound d.hk h _ _ _) (angle_bound d.hj h _ _ _))

theorem Edge.available (h : UniformMesh c σ n r) (he : Even (L+3))
    (hL : side n ≤ L+3) (hx : logSize n x) (p : Plane) (d : Edge n L) :
    ∀ᶠ N : ℕ in atTop, ∃ F, d.symbol he p x c N F := by
  have hh := test h.high he hL hx h.decay h.ready d.hj d.hk
    (h.cert _ d.hj.1) (h.cert _ d.hk.1) p d.o d.src_le d.dst_le
  filter_upwards [hh] with N hn
  obtain ⟨F,hF,hF',hf⟩ := hn
  refine ⟨_,(hF.scale d.amount).mono
    (mul_le_of_le_one_left (exp_pos _).le d.size),fun w => ?_,fun w hw => ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) d.size).trans (hF' _)
  rw [delta,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) d.size).trans (hf w hw.1 hw.2)

end Hubbard.Weave

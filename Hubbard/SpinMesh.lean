module

public import Hubbard.Weave

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}

structure Mesh where
  m : ℕ
  step : ℕ
  d : ℕ
  r : ℕ
  h : ℕ

variable {M N : Mesh} {p : Plane} {z o : Site L}

def Mesh.width (M : Mesh) := (M.m+1)*M.step

def Mesh.position (M : Mesh) (i : Net M.m) : Signal.Index :=
  (i.1.val * M.step, i.2.val * M.step)

def Mesh.loc (M : Mesh) (z : Site L) (i : Net M.m) := walk z (M.position i)

def Mesh.weight (M : Mesh) (z : Site L) (i : Net M.m) := Signal.coeff (M.loc z i) M.step

def Mesh.panel (M : Mesh) (p : Plane) (z : Site L) : Panel (Net M.m) (Space (Site L)) where
  s := fun t i => p.planar (M.weight z i) t
  x := fun t i => (sense (M.weight z i) p.t t:ℂ)
  L := arms M.m
  tag := tip M.m
  d := M.d
  r := M.r
  h := M.h
  mem := fun _ _ => in_arms.mpr (.inl rfl)

def Mesh.admitted (M : Mesh) (p : Plane) (z : Site L) (K : ℕ) (c : ℝ)
    (t : Space (Site L)) := Trig.Fits K c ((M.panel p z).s t)

def Mesh.pure (M : Mesh) (p : Plane) (z : Site L) (c : ℝ)
    (t : Space (Site L)) := ∀ i, Close c ((M.panel p z).s t i)

structure Mesh.Inside (M : Mesh) (z : Site L) (Y : Finset (Site L)) (b : ℝ) : Prop where
  pos : 1 ≤ M.step
  fits : M.step ≤ L+3
  sub : points z M.width ⊆ Y
  small : 1/(M.step:ℝ)^2 ≤ b

theorem Mesh.location (M : Mesh) (z : Site L) (i : Net M.m) :
    points (M.loc z i) M.step ⊆ points z M.width := by
  apply walk_shift
  simp only [position,width,add_mul,one_mul]
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.1.isLt)) _,
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2.isLt)) _⟩

@[simp] theorem Mesh.loc_tip (M : Mesh) (z : Site L) :
    M.loc z (tip M.m 0) = z := by
  simp [loc,position,tip,pin,walk,LocalTurn.Tile.node]

theorem Mesh.support {i : Net M.m} {x : Site L} (h : M.weight z i x ≠ 0) :
    x ∈ points (M.loc z i) M.step := by
  by_contra h'
  simp [weight,Signal.coeff,h'] at h

end Hubbard.Weave

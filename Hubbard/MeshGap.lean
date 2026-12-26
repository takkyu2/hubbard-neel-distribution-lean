module

public import Hubbard.MeshValid

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
variable {M N : Mesh} {p : Plane} {z o y : Site L} {Y : Finset (Site L)}
  {G : Electron.Lattice (Site L)} {C : Space (Site L) → Prop} {K : ℕ} {i : Net M.m} {q : Net N.m}
variable {D T : ℕ} {he : Even (L+3)} {s t : Signal.Index}

def SmallGap (D : ℕ) (i j : ℕ) := i ≤ j+D ∧ j ≤ i+D

def Next (D : ℕ) (s t : Signal.Index) :=
  SmallGap D s.1 t.1 ∧ SmallGap D s.2 t.2

def Packed (s : Signal.Index) (D T : ℕ) := s.1 + D ≤ T ∧ s.2 + D ≤ T

theorem Packed.sub (hp : Packed s D T) (z : Site L) :
    points (walk z s) D ⊆ points z T := walk_shift _ _ hp

theorem square_relative (z : Site L) (h : s.1 ≤ t.1 ∧ s.2 ≤ t.2)
    (g : t.1+j ≤ s.1+D ∧ t.2+j ≤ s.2+D) :
    points (walk z t) j ⊆ points (walk z s) D := by
  have ha : s+(t-s) = t := Prod.ext (by simp only [Prod.fst_add,Prod.fst_sub];omega)
    (by simp only [Prod.snd_add,Prod.snd_sub];omega)
  have hh : Packed (t-s) j D := by
    simp only [Packed,Prod.fst_sub,Prod.snd_sub]
    omega
  simpa only [walk_walk,ha] using hh.sub (walk z s)

theorem next_reach (he : Even (L+3)) (o : Site L) (hp : Packed s (2*D) T)
    (hg : Next D s t) (hj : j ≤ D) (hk : k ≤ D) (hm : 32*D+1 ≤ H) :
    Reach (squareBox he) (points o T) H
      (Signal.coeff (walk o s) j) (Signal.coeff (walk o t) k) := by
  let v : Signal.Index := (min s.1 t.1,min s.2 t.2)
  simp only [Next,SmallGap] at hg
  unfold Packed at hp
  have hv : Packed v (2*D) T := by simp only [Packed,v];omega
  refine reach_square he (hv.sub o) (square_relative _ ?_ ?_) (square_relative _ ?_ ?_) (by omega) <;>
    simp only [v] <;> omega

theorem SmallGap.symm {i j : ℕ} (h : SmallGap D i j) : SmallGap D j i := And.symm h

theorem neighbor_gap {i j : Line m} (h : neighbors i j) (u : ℕ) (h₀ : l ≤ D) :
    SmallGap D (u+i.val*l) (u+j.val*l) := by
  have hi := Nat.mul_le_mul_right l h.1
  have hj := Nat.mul_le_mul_right l h.2
  rw [Nat.succ_mul] at hi hj
  unfold SmallGap
  omega

theorem approximate_index {v w : ℕ} (hw : 0 < w) (hv : v < (m+1)*w) :
    ∃ i : Line m, SmallGap w v (i.val*w) := by
  have h : v/w < m+1 := (Nat.div_lt_iff_lt_mul hw).mpr hv
  refine ⟨⟨v/w,h⟩,?_⟩
  have hg := Nat.mod_add_div v w
  have he := Nat.mod_lt v hw
  simp only [SmallGap,mul_comm (v/w)]
  omega

theorem plus_gap {v w i j : ℕ} (ha : SmallGap 1 v w) (hb : SmallGap l i j)
    (hc : l+1 ≤ D) : SmallGap D (v+i) (w+j) := by
  unfold SmallGap at *
  omega

end Hubbard.Weave

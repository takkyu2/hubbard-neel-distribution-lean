module

public import Hubbard.MeshGap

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

structure Placed (L : ℕ) (M : Mesh) (s : Signal.Index) (T D : ℕ) (b : ℝ) : Prop where
  packed : Packed s (M.width + 2*D) T
  pos : 0 < M.step
  fits : M.step ≤ L+3
  small : 1/(M.step:ℝ)^2 ≤ b
  short : M.step + 1 ≤ D

theorem Placed.inside (h : Placed L M s T D b) (o : Site L) :
    M.Inside (walk o s) (points o T) b := by
  have hp := h.packed
  unfold Packed at hp
  exact ⟨h.pos,h.fits,walk_shift o s (by omega),h.small⟩

theorem Placed.loc (h : Placed L M s T D b) (i : Net M.m) :
    Packed (s+M.position i) (2*D) T := by
  have hp := h.packed
  simp only [Packed,Mesh.width,Nat.succ_mul] at hp
  have hx := Nat.mul_le_mul_right M.step (Nat.le_of_lt_succ i.1.isLt)
  have hy := Nat.mul_le_mul_right M.step (Nat.le_of_lt_succ i.2.isLt)
  simp only [Packed,Mesh.position,Prod.fst_add,Prod.snd_add]
  omega

variable (hσ : 0 < σ)

theorem Placed.link (he : Even (L+3)) (hs : Placed L M s T D b) (ht : Placed L N t T D b)
    (hH : 32*D+1 ≤ H) (h : Next D (s+M.position i) (t+N.position q)) :
    Link (p.scope (squareBox he) (points o T) H b hσ) C
      (M.panel p (walk o s)) i (N.panel p (walk o t)) q := by
  apply (hs.inside o).link hσ (ht.inside o)
  simp only [Mesh.weight,Mesh.loc,walk_walk]
  exact next_reach he o (hs.loc i) h (Nat.le_of_succ_le hs.short)
    (Nat.le_of_succ_le ht.short) hH

theorem Placed.row (he : Even (L+3)) (hs : Placed L M s T D b)
    (hH : 32*D+1 ≤ H) (j : ℕ) (v : Line M.m) :
    Route (M.panel p (walk o s)) (p.scope (squareBox he) (points o T) H b hσ) C
      j (tip M.m j) (pin M.m j,v) M.m := by
  let u := pin M.m j
  refine ⟨fun k => (u,glide u v k),by simp [u,tip],by simp [u],fun _ _ =>
    in_arms.mpr (.inl rfl),fun k _ => ?_⟩
  exact hs.link hσ he hs hH
    ⟨neighbor_gap (i:=u) (j:=u) (by unfold neighbors;omega) _ (Nat.le_of_succ_le hs.short),
      neighbor_gap (glide_neighbors u v k) _ (Nat.le_of_succ_le hs.short)⟩

theorem Placed.column (he : Even (L+3)) (hs : Placed L M s T D b)
    (hH : 32*D+1 ≤ H) (j : ℕ) (v : Line M.m) :
    Route (M.panel p (walk o s)) (p.scope (squareBox he) (points o T) H b hσ) C
      j (v,pin M.m j) (tip M.m j) M.m := by
  let u := pin M.m j
  refine ⟨fun k => (glide v u k,u),by simp [u],by simp [u,tip],fun _ _ =>
    in_arms.mpr (.inr rfl),fun k _ => ?_⟩
  exact hs.link hσ he hs hH
    ⟨neighbor_gap (glide_neighbors v u k) _ (Nat.le_of_succ_le hs.short),
      neighbor_gap (i:=u) (j:=u) (by unfold neighbors;omega) _ (Nat.le_of_succ_le hs.short)⟩

end Hubbard.Weave

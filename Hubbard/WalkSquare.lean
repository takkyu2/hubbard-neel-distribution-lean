module

public import Hubbard.ShortWalk

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY Finset
open scoped ComplexConjugate
namespace Hubbard.Electron
open Fermion
namespace Readout
open Rotations Record Record.Signal Trig
variable {X : Type} [Fintype X] {G : Lattice X} {a : Vector}
  {Y : Finset X} {H : ℕ} {b x ξ A B θ : ℝ} {f g : Space X → ℂ}
variable {p : Plane} {σ : ℝ} {w v : X → ℝ} {C : Space X → Prop}
open LocalTurn.Tile Hubbard.Signal
variable {L m n j k : ℕ} {he : Even (L+3)}
  {Z : Finset (Site L)} {o z y : Site L}
local notation "Λ" => squareBox he

theorem short_walk (he : Even (L+3)) (hi : points o n ⊆ Z)
    (h : j < n) (g : k < n) :
    Short (squareBox he) Z o (LocalTurn.Tile.node o j k) (j+k) := by
  have hm (u v : ℕ) (hu : u < n) (hv : v < n) : LocalTurn.Tile.node o u v ∈ Z :=
    hi (in_square.mpr ⟨(u,v),in_grid.mpr ⟨hu,hv⟩,rfl⟩)
  have hf : Short (squareBox he) Z o (LocalTurn.Tile.node o j 0) j := by
    induction j with
    | zero => exact .inl (by simp [LocalTurn.Tile.node])
    | succ j ih =>
      have hl : j < n := by omega
      refine (ih hl).advance (hm j 0 hl (by omega)) (hm _ 0 h (by omega)) ?_
      have heq : LocalTurn.Tile.node o (j+1) 0 =
          (squareBox he).next (LocalTurn.Tile.node o j 0) false := by
        simp [LocalTurn.Tile.node,squareBox,XY.project,XY.step,add_assoc,Prod.mk_add_mk]
      rw [heq]
      exact multiplicity_pos _ _ _
  induction k with
  | zero => exact hf
  | succ k ih =>
    have hl : k < n := by omega
    refine (ih hl).advance (hm _ _ h hl) (hm _ _ h g) ?_
    have heq : LocalTurn.Tile.node o j (k+1) =
        (squareBox he).next (LocalTurn.Tile.node o j k) true := by
      simp [LocalTurn.Tile.node,squareBox,XY.project,XY.step,add_assoc,Prod.mk_add_mk]
    rw [heq]
    exact multiplicity_pos _ _ _

theorem short_points (he : Even (L+3)) (hi : points o n ⊆ Z) (hz : z ∈ points o n) :
    Short (squareBox he) Z o z (2*n) := by
  obtain ⟨⟨j,k⟩,hj,rfl⟩ := in_square.mp hz
  obtain ⟨h,g⟩ := in_grid.mp hj
  exact (short_walk he hi h g).mono (by omega)

theorem reach_square (he : Even (L+3)) (hi : points o n ⊆ Z)
    (hy : points y j ⊆ points o n) (hz : points z k ⊆ points o n)
    (hh : 16*n+1 ≤ H) : Reach (squareBox he) Z H (Hubbard.Signal.coeff y j) (Hubbard.Signal.coeff z k) := by
  intro l r hl hr
  have h : l ∈ points y j := by
    by_contra hn
    simp [Hubbard.Signal.coeff,hn] at hl
  have g : r ∈ points z k := by
    by_contra hn
    simp [Hubbard.Signal.coeff,hn] at hr
  exact ((short_points he hi (hy h)).symm.join (short_points he hi (hz g))).route (by omega)

end Readout
end Hubbard.Electron

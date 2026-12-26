module

public import Hubbard.FluxLevel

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
variable {c σ : ℝ} {m N : ℕ} {R P E : Finset (Site L)} {α : Probe W n l}
  {x : ℝ} {he : Even (L+3)} {F : W → Space (Site L) → ℝ}

theorem Levels.nonneg (h : Levels n c C) : 0 ≤ C :=
  le_trans (by have := h.pos;positivity) h.lower

theorem Levels.matches (h : Levels n c C) (hm : UniformMesh c σ n m) (hj : Between n j)
    (hL : Weave.side n ≤ L+3) (hv : ∀ z ∈ R, z ∉ P → fine p c r j z) :
    Match W R P (chart p C r j) (broad p r j) C (major n) :=
  ⟨fun z _ => chart_bound p h.nonneg _ _ z,fun z _ => Edge.angle_bound hj hm.high _ z _,
    fun z hz hp => h.agree hm hj hL (hv z hz hp)⟩

structure Retained (α : Probe W n l) (p : Plane) (c : ℝ) (r : Space (Site L))
    (R P E : Finset (Site L)) : Prop where
  sub : R ⊆ W
  interior : ∀ z ∈ R, z ∉ P → fine p c r α.left z ∧ fine p c r α.right z
  side : ∀ z ∈ wall W R (shift α.offset), z ∉ P → fine p c r α.right (shift α.offset z)
  both : ∀ z : W, z.val ∈ R → z.val ∉ E → (α.edge z).accepts p c r

def pad (F : W → Space (Site L) → ℝ) (r : Space (Site L)) (z : Site L) :=
  if h : z ∈ W then F ⟨z,h⟩ r else 0

theorem Retained.interface (h : Levels n c C) (hm : UniformMesh c σ n m) (hL : Weave.side n ≤ L+3)
    (hr : Retained α p c r R P E)
    (z : Site L) (hz : z ∈ wall W R (shift α.offset)) (hp : z ∉ P) :
    |broad p r α.right (shift α.offset z)| ≤ C := by
  rw [← h.agree hm α.hi hL (hr.side z hz hp)]
  exact chart_bound p h.nonneg _ _ _

theorem Retained.restore (h : Levels n c C) (hm : UniformMesh c σ n m) (hL : Weave.side n ≤ L+3)
    (hr : Retained α p c r R P E) (hf : Tested he n F α.edge p x c) :
    |α.value (chart p C r) - ∑ z ∈ R, pad F r z| ≤
      cost W R P E (shift α.offset) (1/l) C (major n) (Real.exp (-((n:ℝ)^102))) := by
  have hf₁ := h.matches (W:=W) hm α.lo hL (fun z hz hp => (hr.interior z hz hp).1)
  have hf₂ := h.matches (W:=W) hm α.hi hL (fun z hz hp => (hr.interior z hz hp).2)
  apply α.flow.restore hr.sub h.nonneg (Real.exp_pos _).le (Real.exp_pos _).le hf₁ hf₂
    (fun h => by rw [α.eq h];exact ⟨rfl,rfl⟩) (hr.interface h hm hL)
  · intro z hz
    rw [pad,dif_pos (hr.sub hz)]
    exact hf.supported.bounded _ r
  intro z hz hz'
  have hh := hf.compare ⟨z,hr.sub hz⟩ r (hr.both _ hz hz')
  rw [α.edge_delta] at hh
  rw [pad,dif_pos (hr.sub hz)]
  exact hh

end Hubbard.Flux

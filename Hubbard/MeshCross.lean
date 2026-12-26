module

public import Hubbard.PlacedMesh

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

def Mesh.into (M N : Mesh) := M.r * M.step ≤ N.width

theorem Mesh.into.pin_lt (h : M.into N) (hj : j < M.r) (hs : 0 < M.step) :
    (pin M.m j).val * M.step < N.width := by
  have hh : (pin M.m j).val < M.r := lt_of_le_of_lt (min_le_left _ _) hj
  exact (Nat.mul_lt_mul_of_pos_right hh hs).trans_le h

variable (hσ : 0 < σ)

theorem Placed.cross (he : Even (L+3)) (hs : Placed L M s T D b) (ht : Placed L N t T D b)
    (hH : 32*D+1 ≤ H) (hg : Next 1 s t) (hM : M.into N) (hN : N.into M)
    (hj : j < M.r) (hk : k < N.r) :
    Cross (p.scope (squareBox he) (points o T) H b hσ) C
      (M.panel p (walk o s)) j (N.panel p (walk o t)) k (max M.m N.m) := by
  obtain ⟨v,hv⟩ := approximate_index (m:=N.m) ht.pos (hM.pin_lt hj hs.pos)
  obtain ⟨w,hw⟩ := approximate_index (m:=M.m) hs.pos (hN.pin_lt hk ht.pos)
  refine ⟨(pin M.m j,w),(v,pin N.m k),M.m,N.m,le_max_left _ _,le_max_right _ _,
    in_arms.mpr (.inl rfl),in_arms.mpr (.inr rfl),hs.row hσ he hH j w,ht.column hσ he hH k v,?_⟩
  exact hs.link hσ he ht hH ⟨plus_gap hg.1 hv ht.short,plus_gap hg.2 hw.symm hs.short⟩

def Calibrated (M : Mesh) (K : ℕ) (c σ A e : ℝ) : Prop :=
  M.r ≤ M.m + 1 ∧ ∃ ε ρ a u, Working c ε σ ρ ∧
    Ready (Trig.total σ) (freeCost ε) ρ M.d (2*(M.m+1)) a u e M.r K ∧
    M.fee K a u ≤ A

variable {A B : ℝ}

theorem Calibrated.valid (hc : Calibrated M K c σ A e)
    (hi : M.Inside z Y b) (ha : ∀ t, C t → M.admitted p z K c t) :
    (M.panel p z).Valid (p.scope G Y H b hσ) C A := by
  obtain ⟨hr,_,_,_,_,hw,ht,hf⟩ := hc
  have hh := hi.valid (H:=H) (G:=G) hσ hw ht hr ha
  refine ⟨hh.nn.trans hf,fun j hj T hT => ?_,hh.error⟩
  obtain ⟨F,hF,he,hv⟩ := hh.controls j hj T hT
  refine ⟨F,hF,he,fun φ => ?_⟩
  obtain ⟨g,hg,he'⟩ := hv φ
  exact ⟨g,hg.mono hf,he'⟩

end Hubbard.Weave

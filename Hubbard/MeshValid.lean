module

public import Hubbard.SpinMesh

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

theorem Mesh.Inside.mass (hi : M.Inside z Y b) (i : Net M.m) :
    (∑ x, |M.weight z i x|) ≤ 1 := by
  simp only [weight,abs_of_nonneg (coeff_positive _ _ _),coeff_total _ hi.pos hi.fits,le_refl]

theorem Mesh.Inside.normal (hi : M.Inside z Y b) (i : Net M.m) :
    Trig.Normal Y b (M.weight z i) := by
  refine ⟨(sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)).trans (hi.mass i),?_⟩
  intro x _
  rw [Mesh.weight,abs_of_nonneg (coeff_positive _ _ _)]
  unfold Signal.coeff
  split
  · exact hi.small
  exact le_trans (by positivity) hi.small

theorem Mesh.Inside.outside (hi : M.Inside z Y b) (i : Net M.m) (x : Site L) (hx : x ∉ Y) :
    M.weight z i x = 0 := by
  by_contra h
  exact hx (hi.sub (M.location z i (Mesh.support h)))

theorem Mesh.Inside.transverse (hi : M.Inside z Y b) (p : Plane)
    (t : Space (Site L)) (i : Net M.m) : ‖(M.panel p z).x t i‖ ≤ 8 := by
  simp only [panel,Complex.norm_real,Real.norm_eq_abs]
  exact (sense_bound (hi.mass i) p.ht t).trans (by norm_num)

def Mesh.fee (M : Mesh) (K : ℕ) (a u : ℝ) :=
  massFactor (Net M.m) K (limitCost a u K)

theorem Mesh.Inside.valid (hi : M.Inside z Y b)
    (hσ : 0 < σ) (hw : Working c ε σ ρ)
    (ht : Ready (Trig.total σ) (freeCost ε) ρ M.d (2*(M.m+1)) a u e M.r K)
    (hr : M.r ≤ M.m+1) (ha : ∀ t, C t → M.admitted p z K c t) :
    (M.panel p z).Valid (p.scope G Y H b hσ) C (M.fee K a u) :=
  Panel.prepare hw ht (arm_strips hr) (fun t i => p.modest (hi.mass i) t) ha
    (fun φ i => p.carrier hσ (hi.normal i) (hi.outside i) φ)

theorem Mesh.Inside.link (hσ : 0 < σ) (hi : M.Inside z Y b) (hq : N.Inside y Y b)
    (hr : Reach G Y H (M.weight z i) (N.weight y q)) :
    Link (p.scope G Y H b hσ) C (M.panel p z) i (N.panel p y) q :=
  p.bilinear hσ (hi.mass i) (hq.mass q) hr

end Hubbard.Weave

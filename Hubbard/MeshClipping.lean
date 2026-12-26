module

public import Hubbard.MeshContinuity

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
variable {A B f x θ ξ : ℝ} {K' : ℕ} {w : Space (Site L)}

def cut (B x : ℝ) := max (-B) (min B x)

theorem cut_exact (h : |x| ≤ B) : cut B x = x := by
  rw [abs_le] at h
  rw [cut,min_eq_right h.2,max_eq_right h.1]

theorem cut_abs (h : 0 ≤ B) (x : ℝ) : |cut B x| ≤ B := by
  rw [cut,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

def Mesh.angle (M : Mesh) (p : Plane) (z : Site L) (B : ℝ) (w : Space (Site L)) :=
  cut B (M.raw p z w)

theorem Mesh.angle_cont (M : Mesh) (p : Plane) (z : Site L) (B : ℝ) :
    Continuous (M.angle p z B) :=
  continuous_const.max (continuous_const.min (M.raw_cont p z))

theorem Mesh.angle_dep (M : Mesh) (p : Plane) (z : Site L) (B : ℝ) :
    DependsOn (M.angle p z B) (points z M.width) :=
  fun _ _ h => congrArg (cut B) (M.raw_dep p z h)

theorem Calibrated.clipped (hm : Calibrated M K c σ A e) (hi : M.Inside z Y b)
    (hσ : 0 < σ) (hp : M.admitted p z K c w) (hB : M.r*A ≤ B) (he : Even (L+3)) :
    M.angle p z B w = M.raw p z w := by
  have hh := hm.valid (G:=squareBox he) (H:=0)
    (C:=M.admitted p z K c) hσ hi (fun _ h => h)
  exact cut_exact (((Complex.abs_re_le_norm _).trans
    (hh.primitive_bound hp (hi.transverse p w))).trans hB)

theorem Mesh.pure.admitted (hp : M.pure p z c w) (K : ℕ) : M.admitted p z K c w :=
  ⟨∅,by simp,fun i _ => hp i⟩

theorem Calibrated.pure (hm : Calibrated M K c σ A e) (hi : M.Inside z Y b)
    (hp : M.pure p z c w) (hB : 8/c + M.drift c e ≤ B) :
    ∀ R, B ≤ R → M.angle p z R w = M.raw p z w := by
  intro R hR
  have h := hm.clean hi hp
  have hc : 0 < c := by obtain ⟨_,_,_,_,_,hv,_⟩ := hm;exact hv.pos
  let P := M.panel p z
  have hm' : c ≤ ‖P.s w (P.tag 0)‖ :=
    (hp _).1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hx := hi.transverse p w (P.tag 0)
  have ht : ‖Trig.principal P w‖ ≤ 8/c := by
    rw [Trig.principal,norm_div]
    exact div_le_div₀ (by norm_num) hx hc hm'
  have hn : |localChart p z M.step w| ≤ 8/c := by
    have hs := (Complex.abs_re_le_norm _).trans ht
    simpa only [P,Trig.principal,Mesh.panel,Mesh.weight,Mesh.loc_tip] using! hs
  apply cut_exact
  apply le_trans _ (hB.trans hR)
  rw [abs_le] at *
  constructor <;> linarith

end Hubbard.Weave

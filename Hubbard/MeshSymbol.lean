module

public import Hubbard.MeshCross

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

def Mesh.raw (M : Mesh) (p : Plane) (z : Site L) (t : Space (Site L)) :=
  ((M.panel p z).primitive t).re

def Mesh.transfer (M N : Mesh) (A B : ℝ) := contrastCost M.r N.r (max M.m N.m) A B

def Mesh.error (M N : Mesh) (σ x A B : ℝ) :=
  (1/2)^M.h * (N.r*B) + M.r*A * (1/2)^N.h +
    tailError σ x (9/4) (M.transfer N A B)

theorem Placed.symbol (he : Even (L+3)) (p : Plane) (o : Site L)
    (hs : Placed L M s T D b) (ht : Placed L N t T D b)
    (hH : 32*D+1 ≤ H) (hg : Next 1 s t) (hM : M.into N) (hN : N.into M)
    (hσ : 0 < σ) (hm : Calibrated M K c σ A e) (hn : Calibrated N K' c σ B f)
    (hx : 0 ≤ x) (hb : b*x ≤ θ) (hξ : x ≤ ξ) :
    ∀ᶠ n : ℕ in atTop, ∃ F, GridTest (squareBox he) p.axis (points o T) H n θ ξ
        (2*M.transfer N A B) F ∧
      (∀ w, |F w| ≤ 9/4 * (2*M.transfer N A B)) ∧
      ∀ w, M.admitted p (walk o s) K c w → N.admitted p (walk o t) K' c w →
        |N.raw p (walk o t) w - M.raw p (walk o s) w - F w| ≤ M.error N σ x A B := by
  let U := fun w => M.admitted p (walk o s) K c w ∧ N.admitted p (walk o t) K' c w
  have hi := hs.inside o
  have hj := ht.inside o
  have h := p.oriented (G:=squareBox he) (Y:=points o T) (H:=H) hσ
    (le_trans (by positivity) hs.small)
  filter_upwards [h.symbol hb hξ hx
    (hm.valid (C:=U) hσ hi (fun _ h => h.1))
    (hn.valid (C:=U) hσ hj (fun _ h => h.2))
    (hi.transverse p) (hj.transverse p) (fun _ h₁ _ h₂ =>
      hs.cross hσ he ht hH hg hM hN h₁ h₂)] with n h'
  obtain ⟨F,hF,hF',he'⟩ := h'
  exact ⟨F,hF,hF',fun w h₁ h₂ => he' w ⟨h₁,h₂⟩⟩

def Mesh.drift (M : Mesh) (c e : ℝ) :=
  M.r * (4*e*(8/c + 8/c)) + (1/2)^M.h * (8/c)

def localChart (p : Plane) (z : Site L) (n : ℕ) (w : Space (Site L)) :=
  ((sense (Signal.coeff z n) p.t w:ℂ) / p.planar (Signal.coeff z n) w).re

theorem Calibrated.clean (hm : Calibrated M K c σ A e) (hi : M.Inside z Y b)
    (hp : M.pure p z c w) :
    |M.raw p z w - localChart p z M.step w| ≤ M.drift c e := by
  obtain ⟨hr,_,_,_,_,hw,ht,_⟩ := hm
  have h := Panel.clean (P:=M.panel p z) hw ht (arm_strips hr)
    (t:=w) (fun i => p.modest (hi.mass i) _) hp (hi.transverse _ _)
  have hh := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re] at hh
  have he : Trig.principal (M.panel p z) w =
      (sense (Signal.coeff z M.step) p.t w:ℂ) / p.planar (Signal.coeff z M.step) w := by
    simp only [Trig.principal,Mesh.panel,Mesh.weight,Mesh.loc_tip]
  rw [he] at hh
  exact hh

end Hubbard.Weave

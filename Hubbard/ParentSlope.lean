module

public import Hubbard.FluxAggregate
public import Hubbard.SymbolSlope
public import Hubbard.ExponentMargins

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
open Fermion
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Finset (Site L)}
    {Z : ι → Finset (Site L)} {D : ι → κ → Finset (Site L)} {π : Config κ}
open Cascade
variable {G : ∀ i, Probe (Q i) n l} {J : ι → Finset κ} {price : κ → ℝ}
  {score : κ → Space (Site L) → ℝ} {F : Label Q → Space (Site L) → ℝ}
  {P E : ι → Finset (Site L)}
variable {μ : Measure (Space (Site L))} {T : Finset κ} {w : κ → ℝ} {d k : ℝ}
  {P E : Space (Site L) → ι → Finset (Site L)}
variable {S : Finset (Site L)} {B₀ : ℕ}

def perParent (Q : ι → Finset (Site L)) (n : ℕ) (i : ι) :=
  Halo.grow (Probe.region (Q i) n) 1

theorem Probe.strong (α : Probe W n l) (p : Plane) (hc : 0 ≤ C) (hn : Large n) (hl : 0 < l)
    (he : Even (L+3)) :
    Slope (squareBox he) (Halo.grow (Probe.region W n) 1)
      (fun r => α.value (chart p C r)) (2*((side n:ℝ)^2*(4*C)/l)) := by
  have hh := SiteBound.slope he (α.score_site p hc hn) (α.score_dep p C hn)
  have hu := slope_mul hh (Nat.cast_nonneg (α:=ℝ) l)
  have heq : (fun r => l * α.score p C r) = fun r => α.value (chart p C r) := by
    funext r
    rw [score,mul_div_cancel₀ _ (by positivity)]
  rw [heq,show (l:ℝ)*(2*((side n:ℝ)^2*(4*C)/l^2)) = 2*((side n:ℝ)^2*(4*C)/l) by field_simp] at hu
  exact hu

theorem aggregate_slope₀ (hc : 0 ≤ C) (hn : Large n) (hl : 0 < l)
    (he : Even (L+3)) (hs : ∀ i, perParent Q n i ⊆ S)
    (hv : Degree univ (perParent Q n) (small x)) (G : ∀ i, Probe (Q i) n l) (p : Plane) :
    Slope (squareBox he) S (aggregate G p C x)
      ((Real.exp x)⁻¹*(small x*(2*((side n:ℝ)^2*(4*C)/l)))) := by
  have hh := hv.slope (fun i _ => hs i) (s:=fun i r => (G i).value (chart p C r))
    (fun i _ => (G i).strong p hc hn hl he) (by positivity)
  have hu := slope_mul hh (inv_nonneg.mpr (Real.exp_pos x).le)
  convert hu using 1
  funext r
  rw [aggregate,div_eq_inv_mul]

theorem width_inverse (hx : Huge x) (hl : Real.exp x ≤ 2*(l:ℝ)) :
    Cap x (l:ℝ)⁻¹ (1/10000 + -1) := by
  have hh := (hx.num (y:=2) (by norm_num) (by norm_num)).mul (generated x (-1))
  refine ⟨by positivity,le_trans ?_ hh.2⟩
  have hl' : 0 < (l:ℝ) := by linarith [Real.exp_pos x]
  rw [powR_neg,powR,one_mul,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ hl' (Real.exp_pos _)).mpr (by linarith)

end Hubbard.Flux

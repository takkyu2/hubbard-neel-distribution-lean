module

public import Hubbard.ParentSlope
public import Hubbard.MeshMargin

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

theorem Levels.cap (hc : Levels n c C) (hn : Large n) (hx : logSize n x) :
    Cap x C (1/1000000) := by
  refine ⟨hc.nonneg,hc.upper.trans (le_trans ?_ (hx.major hn).2)⟩
  exact Real.exp_le_exp.mpr (pow_le_pow_right₀ hn.real_one (by norm_num))

theorem side_cap (hn : Large n) (hx : logSize n x) :
    Cap x ((Weave.side n:ℝ)^2) (1/1000000) := by
  refine ⟨sq_nonneg _,le_trans ?_ (hx.major hn).2⟩
  rw [Weave.side,Nat.cast_pow,← pow_mul]
  exact hn.pow_major (by norm_num)

theorem aggregate_slope (hc : Levels n c C) (hn : Large n) (hx : logSize n x)
    (hl : Real.exp x ≤ 2*(l:ℝ)) (he : Even (L+3)) (hs : ∀ i, perParent Q n i ⊆ S)
    (hv : Degree univ (perParent Q n) (small x)) (G : ∀ i, Probe (Q i) n l) (p : Plane) :
    Slope (squareBox he) S (aggregate G p C x) (powR x (-199/100)) := by
  have hl' : 0 < l := by exact_mod_cast (by linarith [Real.exp_pos x] : 0 < (l:ℝ))
  have ht := hx.huge hn
  have h₁ := (ht.num (y:=4) (by norm_num) (by norm_num)).mul (hc.cap hn hx)
  have h₂ := ((side_cap hn hx).mul h₁).mul (width_inverse ht hl)
  rw [← div_eq_mul_inv] at h₂
  have h₃ := (small_ok x).mul ((ht.num (y:=2) (by norm_num) (by norm_num)).mul h₂)
  have hi := inv_cap x (show powR x 1 ≤ Real.exp x by simp [powR])
  have h₄ := (hi.mul h₃).relax (b:=-199/100) ht.nn (by norm_num)
  exact Cascade.expand (aggregate_slope₀ hc.nonneg hn hl' he hs hv G p) Subset.rfl h₄.1 h₄.2

theorem Levels.scale (hc : Levels n c C) (hn : Large n) (hx : logSize n x)
    (hl : Real.exp x ≤ 2*(l:ℝ)) (hw : Cap x (W.card:ℝ) (2+1/1000000)) :
    1/(l:ℝ) * (W.card * (2*C)) ≤ powR x (1/10000) * Real.exp x := by
  have he : Cap x 2 (1/1000000) := by
    refine ⟨by norm_num,?_⟩
    have h := hn.million
    have hv : (n:ℝ) ≤ x := le_trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hn.real_one (by norm_num : 1 ≤ 100)) hx.1
    exact le_trans (by linarith : 2 ≤ 1/1000000*x+1) (Real.add_one_le_exp _)
  have hi : Cap x (l:ℝ)⁻¹ (1/1000000 + -1) := by
    refine ⟨by positivity,le_trans ?_ (he.mul (generated x (-1))).2⟩
    have hl' : 0 < (l:ℝ) := by linarith [Real.exp_pos x]
    rw [powR_neg,powR,one_mul,← div_eq_mul_inv,← one_div]
    exact (div_le_div_iff₀ hl' (Real.exp_pos _)).mpr (by linarith)
  have hh := hi.mul (hw.mul (he.mul (hc.cap hn hx)))
  rw [one_div,show Real.exp x = powR x 1 by simp [powR],← powR_add]
  exact (hh.relax (hx.huge hn).nn (by norm_num)).2

end Hubbard.Flux

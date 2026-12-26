module

public import Hubbard.ExteriorTilt

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding price single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Hubbard.Electron.Record.Branch.Exterior
open Fermion Charge Exchange ChargeFlow Support Signal Set
variable {I : Type} [Fintype I]
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)}
    {r e T J v t u s R δ c : ℝ} {n d k m q N : ℕ}
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "K₀" => K he ω r e
local notation "𝒪" => Operator (Site L)
variable {D : Exterior (squareBox he) (K he (spinOrder (Site L)) r e) Ω I}
    {W : Operator (Site L) →L[ℝ] ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] ℝ}
    {i j : Site L} {A B : Operator (Site L)}

variable {τ : Timing} {β : ℝ}

theorem Live.slow (h : D.Live τ (k+1) W) (z : Feasible he Y τ r β D.gap)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀) (hn : n < τ.depth)
    (hs : ∀ W', D.Live τ k W' → Priced he ω Y n 0 1 (3*τ.depth) τ.jump R W') :
    SlowTests he ω Y n τ.depth τ.wait r e (τ.error r) τ.jump R D.gap W := by
  obtain ⟨x,p,a,b,U,V,J₀,J₁,hx,hU,hV,hL,hR,hl,hr,hb,rfl⟩ := h
  rw [Timing.before_step] at hl
  rw [Timing.after_step] at hr
  have hsub (l : ℕ) (hl : l ≤ 6*τ.depth+2*τ.degree+2) : Halo.grow Y l ⊆ Ω :=
    (Halo.grow_mono Y hl).trans hy
  have hd := Mask.duration_pos (Halo.grow Y n)
  have ht := z.length n hn
  have hp := z.memory.time.trans (z.after_le k)
  have hq := z.memory.size
  have ht₀ := z.memory.time
  have hi (s : ℝ) (h : s ∈ Icc 0 (Mask.duration (Halo.grow Y n))) :
      a.1+s ∈ Icc a.1 b.1 := ⟨by linarith [h.1],by linarith [h.2]⟩
  obtain ⟨l,m,h⟩ := free_cut hR
  intro y hy' θ hθ
  let B := Mask.slowField ω (Halo.grow Y n) θ
  have had : Mask.Admissible ω (Halo.grow Y n) B := Mask.slow_allowed _ _ hθ
  refine ⟨D.tiltedAt x (U * developed J₀ 0) V a l m B,
    h.tilted_start ..,h.tilted_scalar (hi _ (right_mem_Icc.mpr hd.le)) hx hU hV hL hb
      (widen had (hsub _ (by omega))) hy',slow_path ..,?_,?_⟩
  · intro s hst
    obtain ⟨w,J,N,hw,hj,hN,he,hw'⟩ := h.live_tilt ⟨hst.1,hst.2.trans ht⟩ hx hU hV hL hb
      (by linarith : τ.before k ≤ a.1-p.1) hr hp
    obtain ⟨_,_,hc⟩ := free_cut hj
    rw [he]
    exact ⟨_,hc.masked_split hw hL (by linarith [z.wait_le k]) ht₀ z.tail (by omega)
      (piece hU) (piece (compose (unmarked hN) hV)) hx hh (hsub _ (by omega)) had,
      (hs _ hw').narrow le_rfl le_rfl (by omega)⟩
  intro s hst
  have ha : Near ω (Halo.grow Y n) (y • heat B (Mask.duration (Halo.grow Y n)-s)) :=
    fun _ h => ((Near.allowed had).heat _ _ h).smul_right _
  exact h.tilted_deriv (hi s hst) y (ha.mono (hsub _ (by omega)))
    ((ha.generator he r 1 e).mono (hsub _ (by omega))) x (U * developed J₀ 0) V

theorem Live.diagonal (h : D.Live τ (k+1) W) (z : Feasible he Y τ r β D.gap)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀) (hn : n < τ.depth) (hR : β ≤ R)
    (hs : ∀ W', D.Live τ k W' → Priced he ω Y n 0 1 (3*τ.depth) τ.jump R W')
    (ha : Circuit ω Λ (Halo.grow Y n) 0 A) : ‖W A‖ ≤ R := by
  obtain ⟨h₀,h₁⟩ := h.clear (n:=n) z
    ((Halo.grow_mono Y (show n+τ.depth ≤ padding τ by unfold padding;omega)).trans hy) hh
  have hq := z.memory.size
  have hm := z.merge n hn _ ⟨(Mask.duration_pos _).le,le_max_right _ _⟩
  exact ((h.slow z hy hh hn hs).no_transport z.memory (z.base.trans hR) (z.full hR)
    (hm.mono (Halo.grow_mono Y (by omega)) hR) h₀ h₁
    ((hs W (h.drop z.memory.time z.rate.slow)).narrow le_rfl le_rfl (by omega)) ha).trans
    (z.diagonal n hn R hR)

end Hubbard.Electron.Record.Branch.Exterior

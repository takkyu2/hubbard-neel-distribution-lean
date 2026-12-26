module

public import Hubbard.ExteriorRead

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

variable {p a b f : Stamp} {J₀ J₁ J₂ : Sheet I (Site L)}
    {l h' : ℝ → Sheet I (Site L)} {x : ℂ} {U V : I × Face → Operator (Site L)}

variable {τ : Timing} {β : ℝ}

theorem Live.pulse (h : D.Live τ (k+1) W) (z : Feasible he Y τ r β c)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀)
    (hu : k+1 ≤ 3*τ.depth) (hn : n < τ.depth) (hR : β ≤ R)
    (hs : Priced he ω Y n (d+1) 1 (3*τ.depth) τ.jump R W)
    (hB : ∀ W', D.Live τ k W' → ∀ B, Circuit ω Λ (Halo.grow Y n) d B →
      ‖W' B‖ ≤ R / τ.scale)
    (hA : Circuit ω Λ (Halo.grow Y n) (d+1) A) : ‖W A‖ ≤ R := by
  have hsub (l : ℕ) (hl : l ≤ 6*τ.depth+2*τ.degree+2) : Halo.grow Y l ⊆ Ω :=
    (Halo.grow_mono Y hl).trans hy
  obtain ⟨h₀,h₁⟩ := h.clear (n:=n) z (hsub _ (by omega)) hh
  obtain ⟨x,p,b,f,U,V,J,R',hx,hU,hV,hL,hR',hl,hr,hb,rfl⟩ := h
  rw [Timing.before_step] at hl
  rw [Timing.after_step] at hr
  have ht := z.end_time hu
  have hm := z.merge n hn _ ⟨ht.1,ht.2.trans (le_max_left _ _)⟩
  obtain ⟨l,m,h⟩ := free_cut hL
  have hq := z.memory.size
  have hd := h.two hl z.memory.time z.tail (by omega)
    (piece hU) (piece (compose (unmarked hR') hV)) hx hh
    (hsub (n+4*τ.depth+τ.depth) (by omega))
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<2) z.positive)
  refine le_trans (hd.descend z.memory (z.base.trans hR) (z.full hR) ht.1
    (hm.mono (Finset.Subset.refl _) hR) hs h₀ h₁ hA z.rate z.depth_cost (z.support _ hn)
    z.one z.decay ?_) (z.step n hn R hR _ ht)
  have ht₀ := z.memory.time
  obtain ⟨a,J₀,J₁,ha,hj,hf,he,_,he'⟩ := h.trailing (s:=τ.before k)
    ⟨by linarith,by linarith [ht.1]⟩
  rw [he']
  rw [he,mul_assoc] at hb
  exact readings z hn hx hU hV hj hf hR' (by linarith) (by linarith) hr hb hy hh hB

end Hubbard.Electron.Record.Branch.Exterior

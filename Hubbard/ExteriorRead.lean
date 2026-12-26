module

public import Hubbard.ExteriorSeat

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

def padding (τ : Timing) := 6*τ.depth+2*τ.degree+2

theorem readings (z : Feasible he Y τ r β c) (hn : n < τ.depth)
    (hx : ‖x‖ ≤ 1) (hu : D.Segment D.p p U) (hv : D.Segment f D.q V)
    (hf : D.Free p a J₀) (hj : D.Free a b J₁) (hr : D.Free b f J₂)
    (hd : τ.wait ≤ a.1-p.1) (hl : τ.before k ≤ b.1-a.1)
    (ht : τ.after k + τ.drift ≤ f.1-b.1) (heq : D.same U V (J₀*(J₁*J₂)))
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀)
    (hB : ∀ W', D.Live τ k W' → ∀ B, Circuit ω Λ (Halo.grow Y n) d B → ‖W' B‖ ≤ R) :
    Reads he ω Y n τ.degree τ.depth d τ.drift τ.wait r e (τ.error r)
      (seatCost τ.degree τ.flash R)
      (D.pair x (U * developed J₀ 0) (developed J₁ 0) (developed J₂ 0 * V)) := by
  intro i hi j hj' _ B hb _
  rw [pair_second]
  obtain ⟨l,m,h⟩ := free_cut hr
  have hsub (l : ℕ) (hl : l ≤ 6*τ.depth+2*τ.degree+2) : Halo.grow Y l ⊆ Ω :=
    (Halo.grow_mono Y hl).trans hy
  have hA := (Circuit.mask (o:=ω) (G:=Λ) (Mask.Product.seat ω hi hj')).mono (hsub n (by omega))
  have hU := (piece (compose hu (unmarked hf))).join (Piece.patch hA.patch)
  have htime := (add_le_add_left (z.after_le k) τ.drift).trans ht
  refine ⟨_,h.sample z.memory.time z.rate.slow htime hj ((z.wait_le k).trans hl)
    hU (piece hv) hh hx (hsub _ (by omega)) z.tail (hsub _ (by omega)),?_⟩
  intro s hs
  obtain ⟨hi₀,hi₁⟩ := shift_inside hs z.rate.slow ht
  have hpos := z.memory.time.trans (z.after_le k)
  obtain ⟨w,hw,h₀,h₁,he⟩ := h.split _ ⟨hi₀,by linarith⟩
  rw [scan_flip]
  rw [he,← mul_assoc J₁] at heq
  exact recover_seat z hn hx hu hv hf (hj.join h₀) h₁ hd
    (by linarith : τ.before k ≤ w.1-a.1) (by linarith) heq (hsub _ (by omega)) hi hj' hb
    (fun W hW => hB W hW B hb)

theorem Live.clear (h : D.Live τ k W) (z : Feasible he Y τ r β c)
    (hy : Halo.grow Y (n+τ.depth) ⊆ Ω) (hh : (K₀)ᴴ = K₀) :
    Clears he ω (Halo.grow Y n) τ.wait r (τ.error r) τ.depth W ∧
    Clears he ω (Halo.grow Y n) τ.wait r (τ.error r) τ.depth (backwards W) := by
  obtain ⟨x,p,a,b,U,V,L,R,hx,hU,hV,hL,hR,hl,hr,_,rfl⟩ := h
  obtain ⟨_,_,hf⟩ := free_cut hL
  obtain ⟨_,_,hg⟩ := free_cut hR
  have hu := piece (compose hU (unmarked hL))
  have hv := piece (compose (unmarked hR) hV)
  exact ⟨(hg.ready_right ((z.after_le k).trans hr) hu (piece hV) hx).clears
      z.memory.time z.tail hy,
    (hf.ready_left ((z.wait_le k).trans hl) (piece hU) hv hx hh).clears
      z.memory.time z.tail hy⟩

end Hubbard.Electron.Record.Branch.Exterior

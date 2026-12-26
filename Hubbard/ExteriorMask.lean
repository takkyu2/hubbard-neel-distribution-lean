module

public import Hubbard.ExteriorSlots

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

theorem Cut.masked (h : Cut D a b J₁ l h') (htime : b.1-a.1=t)
    (hf : D.Free p a J₀) (hd : T ≤ a.1-p.1)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) (hq : 1 ≤ q)
    (hu : D.Piece D.p p U) (hv : D.Piece b D.q V) (hx : ‖x‖ ≤ 1)
    (hh : (K₀)ᴴ = K₀) (hy : Halo.grow Y (n+q) ⊆ Ω)
    (hB : Mask.Admissible ω (Halo.grow Y n) B) :
    MaskedInterval he ω (Halo.grow Y n) t T r e (Charge.loss T r q) q (heat B)
      (fun s => D.reverseAt x (U * developed J₀ 0) V b J₁ l h' 0 B (b.1-s)) := by
  have hy₀ := (Halo.grow_mono Y (Nat.le_add_right ..)).trans hy
  have hi (s : ℝ) (hs : s ∈ Icc 0 t) : b.1-s ∈ Icc a.1 b.1 :=
    ⟨by linarith [hs.2],by linarith [hs.1]⟩
  refine ⟨?_,?_,?_⟩
  · intro s hs d A ha
    exact h.trailing_bound (hi s hs) (hu.join (piece (unmarked hf))) hv (widen hB hy₀)
      hx (ha.mono hy₀)
  · intro s hs
    obtain ⟨w,J,N,hw,hj,hn,_,he,_⟩ := h.trailing (hi s hs)
    obtain ⟨l₀,m₀,hc⟩ := free_cut (hf.join hj)
    simp only [he,mul_assoc U,← developed_mul]
    exact (hc.ready_left (by linarith [hs.2] : T ≤ w.1-p.1) hu
      ((piece (develop hn (widen hB hy₀))).join hv) hx hh).clears ht hr hy
  intro v hv' s hs d A ha
  have hn := (Near.circuit ha).mul ((Near.allowed hB).heat (v-s))
  exact h.trailing_heat (hi s ⟨hs.1,hs.2.trans hv'.2⟩) v (hn.mono hy₀)
    ((hn.generator he r 1 e).mono ((Halo.grow_mono Y (by omega)).trans hy)) x _ _

theorem Cut.masked_split (h : Cut D a b J₁ l h') (htime : b.1-a.1=t)
    (hf : D.Free p a J₀) (hd : T ≤ a.1-p.1)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) (hq : 1 ≤ q)
    (hu : D.Piece D.p p U) (hv : D.Piece b D.q V) (hx : ‖x‖ ≤ 1)
    (hh : (K₀)ᴴ = K₀) (hy : Halo.grow Y (n+1+(q+q)+q) ⊆ Ω)
    (hB : Mask.Admissible ω (Halo.grow Y n) B) :
    MaskedSplit he ω Y n q t T r e (Charge.loss T r q) (heat B)
      (D.eval x (U * developed J₀ 0 * developed J₁ B) V)
      (D.eval x (U * developed J₀ 0 * developed J₁ 0) V) := by
  intro k _ A ha
  have hp := ha.mono ((Halo.grow_mono Y (by omega)).trans hy)
  refine ⟨fun s => D.reverseAt x (U * developed J₀ 0) (insertAt I A * V)
    b J₁ l h' 0 B (b.1-s),h.masked htime hf hd ht hr hq hu
    ((Piece.patch hp.patch).join hv) hx hh hy (widen hB (Halo.grow_mono Y (by omega))),?_,?_⟩
  · intro C
    dsimp only
    rw [sub_zero,right_value,eval,eval,move_right]
  dsimp only
  rw [show b.1-t = a.1 by linarith,h.left_value _ _ _ _ _ Near.one,
    eval,observe_one,eval,observe_apply]
  simp only [mul_assoc]

end Hubbard.Electron.Record.Branch.Exterior

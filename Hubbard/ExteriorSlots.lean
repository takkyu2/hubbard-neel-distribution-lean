module

public import Hubbard.TrailingHeat
public import Hubbard.DeepSchedule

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

theorem Cut.corridor (h : Cut D p a J₀ l h') (hd : T+t ≤ a.1-p.1)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) (hq : 1 ≤ q)
    (hu : D.Piece D.p p U) (hv : D.Piece a D.q V) (hx : ‖x‖ ≤ 1)
    (hh : (K₀)ᴴ = K₀) (hy : Halo.grow Y (n+q) ⊆ Ω) :
    Corridor he ω (Halo.grow Y n) t T r e (Charge.loss T r q) q
      (fun s => D.reverseAt x U V a J₀ l h' 0 0 (a.1-s)) := by
  have hy₀ := (Halo.grow_mono Y (Nat.le_add_right ..)).trans hy
  have hi (s : ℝ) (hs : s ∈ Icc 0 t) : a.1-s ∈ Icc p.1 a.1 :=
    ⟨by linarith [hs.2],by linarith [hs.1]⟩
  refine ⟨?_,?_,?_⟩
  · intro s hs d B hb
    exact h.trailing_bound (hi s hs) hu hv (no_penalty ..) hx (hb.mono hy₀)
  · intro s hs
    exact (h.trailing_ready (by linarith [hs.2] : T+s ≤ a.1-p.1) hs.1 ht hu hv
      (no_penalty ..) hx hh).clears ht hr hy
  intro s hs d B hb
  have hn := Near.circuit hb
  exact h.trailing_d (hi s hs) (hn.mono hy₀)
    ((hn.generator he r 1 e).mono ((Halo.grow_mono Y (by omega)).trans hy)) x U V

theorem Cut.two (h : Cut D p a J₀ l h') (hd : T+t ≤ a.1-p.1)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8) (hq : 1 ≤ q)
    (hu : D.Piece D.p p U) (hv : D.Piece a D.q V) (hx : ‖x‖ ≤ 1)
    (hh : (K₀)ᴴ = K₀) (hy : Halo.grow Y (n+q) ⊆ Ω) :
    TwoSlots he ω (Halo.grow Y n) t T r e (Charge.loss T r q) q
      (D.eval x (U * developed J₀ 0) V) (D.separateAt x U V a J₀ l h') := by
  refine ⟨fun A B => D.separateAt_start ..,?_⟩
  intro k B hb
  simp only [separateAt_flip]
  have hp := hb.mono ((Halo.grow_mono Y (Nat.le_add_right ..)).trans hy)
  exact h.corridor hd ht hr hq hu ((Piece.patch hp.patch).join hv) hx hh hy

end Hubbard.Electron.Record.Branch.Exterior

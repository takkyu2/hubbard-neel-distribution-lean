module

public import Hubbard.ExteriorScan
public import Hubbard.LocalStage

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

theorem Cut.stage (h : Cut D a b J₁ l h') (hT : 0 ≤ T) (ht : 0 ≤ u)
    (hr : T+u ≤ b.1-a.1) (hf : D.Free p a J₀) (hl : T ≤ a.1-p.1)
    (hu : D.Piece D.p p U) (hv : D.Piece b D.q V) (hh : (K₀)ᴴ = K₀)
    (hx : ‖x‖ ≤ 1) (hy : Halo.grow Y (n+(N+1)) ⊆ Ω) :
    LocalStage he ω (Halo.grow Y n)
      (fun t => retro (D.scan x (U * developed J₀ 0) V a l h' u t)) N T r e u := by
  have hi (s : ℝ) (hs : s ∈ Icc 0 1) : a.1+u*s ∈ Icc a.1 b.1 := by
    obtain ⟨h₀,h₁⟩ := shift_inside hs ht hr
    exact ⟨h₀,by linarith⟩
  have hy₀ := (Halo.grow_mono Y (Nat.le_add_right ..)).trans hy
  refine ⟨?_,?_,?_⟩
  · intro d B hb s hs
    rw [retro_apply,scan]
    exact h.unit (hi s hs) (hu.join (piece (unmarked hf))) hv
      (no_penalty ..) (no_penalty ..) hx ((hb.mono hy₀).adjoint.spend)
  · intro B hb _ s hs
    have hn := Near.patch hb
    exact h.scan_deriv (hi s hs) (hn.mono hy₀)
      ((hn.generator he r 1 e).mono ((Halo.grow_mono Y (by omega)).trans hy)) hh x (U * developed J₀ 0) V
  intro B hb i hi _
  refine ⟨opens_from_right (e:=e) (fun s hs => ?_) hi hy hb,
    opens_from_left (e:=e) (fun s hs => ?_) hi hy hb⟩
  · exact (h.scan_ready hs hT ht hr hf hl hu hv hh hx).2
  change Ready Λ K₀ Ω T (backwards (backwards (D.scan x (U * developed J₀ 0) V a l h' u s)))
  rw [backwards_back]
  exact (h.scan_ready hs hT ht hr hf hl hu hv hh hx).1

theorem Cut.sample (h : Cut D a b J₁ l h') (hT : 0 ≤ T) (ht : 0 ≤ u)
    (hr : T+u ≤ b.1-a.1) (hf : D.Free p a J₀) (hl : T ≤ a.1-p.1)
    (hu : D.Piece D.p p U) (hv : D.Piece b D.q V) (hh : (K₀)ᴴ = K₀)
    (hx : ‖x‖ ≤ 1) (hy : Halo.grow Y (n+N+(N+1)) ⊆ Ω)
    (hz : |r| * price 24 q ≤ 1/8) (hw : Halo.grow Y (n+1+q+q) ⊆ Ω) :
    SampleRight he ω Y n N q u T r e (Charge.loss T r q)
      (D.eval x (U * developed J₀ 0) (developed J₁ 0 * V))
      (D.scan x (U * developed J₀ 0) V a l h' u) := by
  obtain ⟨h₀,h₁⟩ := h.scan_ready (left_mem_Icc.mpr zero_le_one) hT ht hr hf hl hu hv hh hx
  rw [h.scan_start] at h₀ h₁
  exact ⟨h.scan_start ..,h₀.clears hT hz hw,h₁.clears hT hz hw,
    (h.stage hT ht hr hf hl hu hv hh hx hy).sample_rate⟩

end Hubbard.Electron.Record.Branch.Exterior

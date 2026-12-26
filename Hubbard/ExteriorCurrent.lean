module

public import Hubbard.ExteriorSlow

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

theorem reduction (z : Feasible he Y τ r β D.gap)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀) :
    Reduction he ω Y τ.depth τ.scale β (D.Live τ) where
  unit := by
    intro k W hW d A hA
    exact hW.unit (hA.mono ((Halo.grow_mono Y
      (show 4*τ.depth ≤ padding τ by unfold padding;omega)).trans hy))
  forget := fun {_ _} hW => hW.drop z.memory.time z.rate.slow
  diagonal := by
    intro k W _ hW n hn R hR hs A hA
    exact hW.diagonal z hy hh hn hR hs hA
  pulse := by
    intro k W hu hW n d hn R hR hs hB A hA
    exact hW.pulse z hy hh hu hn hR hs hB hA

theorem circuit (h : D.Live τ (3*τ.depth) W) (z : Feasible he Y τ r β D.gap)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀)
    (ha : Circuit ω Λ Y d A) : ‖W A‖ ≤ τ.scale^d * β :=
  (reduction z hy hh).apply z.weight z.base z.cap h ha

theorem current (h : D.Live τ (3*τ.depth) W) (z : Feasible he Y τ r β D.gap)
    (hy : Halo.grow Y (padding τ) ⊆ Ω) (hh : (K₀)ᴴ = K₀)
    (ha : Current.Walk Λ (↑Y) i j d) : ‖W (Current.twist ω i j)‖ ≤ (2*τ.scale)^d * β :=
  (reduction z hy hh).current z.weight z.base z.cap h ha

end Hubbard.Electron.Record.Branch.Exterior

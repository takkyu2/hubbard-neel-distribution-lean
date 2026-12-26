module

public import Hubbard.ExteriorLive

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}
variable {Z : Finset X}
open Support
variable {r e t u : ℝ}
variable {H Q : Operator X}
variable {p q w : Stamp} {L R : Sheet I X}
variable {C : ℝ} {z : I → ℂ}
local notation "Γ" => globalSign X
variable {U V : I × Face → Operator X} {x : ℂ} {N : ℝ}
    {ℓ : Operator X →L[ℝ] ℝ}
namespace Exterior
variable {D : Exterior Λ H Y I}
open Set
variable {l m : ℝ → Sheet I X} {A₀ A₁ : Operator X}
    {g : ℝ → Operator X} {s : ℝ}
variable {T : ℝ} {W : Operator X →L[ℝ] ℝ}

theorem scan_flip (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (p : Stamp) (J : Sheet I X) (l m : ℝ → Sheet I X) (u s : ℝ)
    (A B : Operator X) :
    D.scan x (U * insertAt I A * developed J 0) V p l m u s B =
    D.eval x U (developed (J * l (p.1+u*s)) 0 *
      (insertAt I B * (developed (m (p.1+u*s)) 0 * V))) A := by
  simp only [scan,along,eval,observe_apply,developed_mul,mul_assoc]

end Exterior

end Branch
end Record
end Hubbard.Electron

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

theorem recover_seat (z : Feasible he Y τ r β c) (hn : n < τ.depth)
    (hx : ‖x‖ ≤ 1) (hu : D.Segment D.p p U) (hv : D.Segment f D.q V)
    (hf : D.Free p a J₀) (hj : D.Free a b J₁) (hr : D.Free b f J₂)
    (hd : τ.wait ≤ a.1-p.1) (hl : τ.before k ≤ b.1-a.1)
    (ht : τ.after k ≤ f.1-b.1) (heq : D.same U V (J₀*(J₁*J₂)))
    (hy : Halo.grow Y (n+τ.degree+1+1) ⊆ Ω)
    (hi : i ∈ Halo.grow Y n) (hj' : j ∈ Halo.grow Y n)
    (ha : Circuit ω Λ (Halo.grow Y n) d A)
    (hB : ∀ W', D.Live τ k W' → ‖W' A‖ ≤ R) :
    ‖D.eval x (U * developed J₀ 0)
      (developed J₁ 0 * (insertAt I A * (developed J₂ 0 * V))) (seat ω i j)‖ ≤
      seatCost τ.degree τ.flash R := by
  have hy₀ := (Halo.grow_mono Y (show n ≤ n+τ.degree+1+1 by omega)).trans hy
  have hV := (piece (unmarked hj)).join ((Piece.patch (ha.mono hy₀).patch).join
    ((piece (unmarked hr)).join (piece hv)))
  have hlen := z.width.trans hd
  obtain ⟨l,m,h⟩ := free_cut hf
  refine Flashes.estimate (he:=he) (e:=e) ?_ z.short (z.short_cost _ hn) hi hj'
  intro B hb
  have had := Mask.duo_field hb (hy₀ hi) (hy₀ hj')
  refine ⟨_,D.blip_start ..,h.flash z.short.le hlen (piece hu) hV hx hy had,?_⟩
  intro s hs
  obtain ⟨W',hw,hw'⟩ := h.live_blip (blip_inside hs z.short.le hlen) hx hu hv hj hr
    hl ht heq had A
  rw [hw']
  exact hB W' hw

end Hubbard.Electron.Record.Branch.Exterior

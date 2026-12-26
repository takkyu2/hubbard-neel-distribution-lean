module

public import Hubbard.HeatRecursion

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

open scoped ComplexOrder
variable {s₀ t₀ : ℝ}
  {Ψ : Operator (Site L) →L[ℝ] E}

variable {ξ : ℝ} {D : Operator (Site L)}

variable {M : ℕ}

variable {Gm : ℝ → Operator (Site L)}

variable {α β : ℝ} {k : ℕ}
  {Live : ℕ → (Operator (Site L) →L[ℝ] E) → Prop}

variable {τ : Timing}



variable [CompleteSpace E]
local notation "Ωq" => Halo.grow Y τ.depth

theorem Feasible.reduction (h : Feasible he Y τ r β c) (hk : (H₀).PosSemidef) :
    Reduction he ω Y τ.depth τ.scale β (Available (E:=E) ω Ωq H₀ τ c) where
  unit := by
    intro k W hW d V hV
    exact h.unit hk hW hV
  forget := by
    intro k W hW
    exact h.drop hW
  diagonal := by
    intro k W _ hW n hn R hR hp V hV
    exact h.close_zero hk hW hn hR hp hV
  pulse := by
    intro k W hu hW n d hn R hR hp hB V hV
    exact h.close_pulse hk hu hW hn hR hp hB hV

theorem Feasible.read (h : Feasible he Y τ r β c) (hk : (H₀).PosSemidef)
    (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖) (hh : RecordBound ω Ωq H₀ τ.span c Ψ)
    (hV : Circuit ω Λ Y d V) :
    ‖Ψ (surround H₀ (τ.before (3*τ.depth)) (τ.after (3*τ.depth)) V)‖ ≤ τ.scale^d * β := by
  have hw : Available ω Ωq H₀ τ c (3*τ.depth) (Ψ.comp
      (surround H₀ (τ.before (3*τ.depth)) (τ.after (3*τ.depth)))) :=
    ⟨_,_,Ψ,le_rfl,le_rfl,hf,hh,rfl⟩
  have heq := (h.reduction (E:=E) hk).apply h.weight h.base h.cap hw hV
  simpa only [ContinuousLinearMap.comp_apply] using heq

theorem Feasible.current (h : Feasible he Y τ r β c) (hk : (H₀).PosSemidef)
    (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖) (hh : RecordBound ω Ωq H₀ τ.span c Ψ)
    (hV : Current.Walk Λ (↑Y) x₀ y₀ d) :
    ‖Ψ (surround H₀ (τ.before (3*τ.depth)) (τ.after (3*τ.depth))
      (Current.twist ω x₀ y₀))‖ ≤ (2*τ.scale)^d * β := by
  have hw : Available ω Ωq H₀ τ c (3*τ.depth) (Ψ.comp
      (surround H₀ (τ.before (3*τ.depth)) (τ.after (3*τ.depth)))) :=
    ⟨_,_,Ψ,le_rfl,le_rfl,hf,hh,rfl⟩
  have heq := (h.reduction (E:=E) hk).current h.weight h.base h.cap hw hV
  simpa only [ContinuousLinearMap.comp_apply] using heq


end Charge
end Hubbard.Electron

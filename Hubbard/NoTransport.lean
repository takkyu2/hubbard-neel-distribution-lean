module

public import Hubbard.SlowField
public import Hubbard.FieldRun
public import Hubbard.ReadCircuit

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



theorem slow_path (ω : Ordering (Site L)) (Ω : Finset (Site L)) (θ : Site L → ℝ) :
    MaskPath Ω (Mask.duration Ω) (heat (slowField ω Ω θ)) := by
  refine ⟨Flow.zero _,fun s hs => ?_⟩
  rw [slow_heat]
  exact phaseProduct_product _ (mul_nonneg (div_nonneg hs.1
    (duration_pos _).le) (attenuation_pos _).le) _

def SlowTests (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (n q : ℕ) (T r e δ J R c : ℝ) (W : Operator (Site L) →L[ℝ] E) :=
  ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ θ : Site L → ℝ, (∀ i, |θ i| ≤ Real.pi) →
    ∃ Z, FieldRun he ω Y n q (Mask.duration (Halo.grow Y n)) T r e δ J R c
      (heat (slowField ω (Halo.grow Y n) θ)) z W Z

def diagonalCost (he : Even (L+3)) (Ω : Finset (Site L)) (q : ℕ) (r J δ R c : ℝ) :=
  cleanPrice Ω r J δ R q + Real.exp 1 * (c +
    ((Ω.card:ℝ) * (δ + burst r J q * R) + swing he Ω r (2*J) R * Mask.duration Ω))

variable [CompleteSpace E]

theorem SlowTests.no_transport (h : SlowTests he ω Y n q T r e δ J R c W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+1+q)) (Mask.duration (Halo.grow Y n)) r J δ R q)
    (h₀ : Clears he ω (Halo.grow Y n) T r δ q W)
    (h₁ : Clears he ω (Halo.grow Y n) T r δ q (backwards W))
    (hs : Priced he ω Y n 0 1 q J R W)
    (hV : Circuit ω Λ (Halo.grow Y n) 0 V) :
    ‖W V‖ ≤ diagonalCost he (Halo.grow Y n) q r J δ R c := by
  have hf := h₀.both_clean h₁ hw hR hs hV
  obtain ⟨D,hD,heq⟩ := hV.no_steps
  rw [heq] at hf
  unfold diagonalCost cleanPrice
  refine (norm_le_norm_sub_add ..).trans (add_le_add hf (hD.slow ω ?_))
  intro z hz θ hθ
  obtain ⟨Z,hZ⟩ := h z hz θ hθ
  exact hZ.project hz (duration_pos _).le hw hR ht ha h₁ hs


end Charge
end Hubbard.Electron

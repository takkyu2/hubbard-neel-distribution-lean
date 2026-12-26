module

public import Hubbard.TiltedSplit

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



theorem slow_contraction (o : Ordering X) (S : Finset X) (θ : X → ℝ)
    (s : ℝ) (hs : 0 ≤ s) : ‖heat (slowField o S θ) s‖ ≤ 1 := by
  rw [slow_heat]
  exact (phaseProduct_product _ (mul_nonneg (div_nonneg hs
    (duration_pos _).le) (attenuation_pos _).le) _).norm

theorem tilted_tests (hk : (H₀).PosSemidef) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (ht : 0 ≤ T) (hr : |r| * price 24 q ≤ 1/8)
    (hs : T ≤ s₀) (hu : Mask.duration (Halo.grow Y n) ≤ t₀)
    (hP : ∀ s ∈ Icc 0 (Mask.duration (Halo.grow Y n)), Priced he ω Y n 0 1 (q+1) J R
      (Ψ.comp (surround H₀ (s₀+s) (t₀-s))))
    (hc : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ D, Mask.Admissible ω (Halo.grow Y n) D →
      ‖Ψ (tilted H₀ D s₀ t₀ (Mask.duration (Halo.grow Y n)) (z • 1))‖ ≤ c) :
    SlowTests he ω Y n q T r e (loss T r q) J R c (Ψ.comp (surround H₀ s₀ t₀)) := by
  intro z hz θ hθ
  let D := slowField ω (Halo.grow Y n) θ
  refine ⟨fun s => Ψ.comp (tilted H₀ D s₀ t₀ s),?_,hc z hz _ (slow_allowed ω _ hθ),
    slow_path ..,?_,?_⟩
  · rw [tilted_zero]
  · exact fun s h => ⟨_,split_tilted hk (slow_contraction ω _ θ) hf ht hr hs (h.2.trans hu),hP s h⟩
  intro s h
  have hg := Ψ.hasFDerivAt.comp_hasDerivAt s
    (field_variable H₀ D (heat H₀ s₀) t₀ (Mask.duration (Halo.grow Y n)) s z)
  rw [map_neg] at hg
  exact hg



variable [CompleteSpace E]

theorem heat_terminal (hk : (H₀).PosSemidef) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (hr : |r| * price 24 q ≤ 1/8)
    (hs : T ≤ s₀) (hb : T ≤ t₀) (hu : Mask.duration (Halo.grow Y n) ≤ t₀)
    (hw : Window T r J (loss T r q) q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+1+q)) (Mask.duration (Halo.grow Y n)) r J (loss T r q) R q)
    (hP : ∀ s ∈ Icc 0 (Mask.duration (Halo.grow Y n)), Priced he ω Y n 0 1 (q+1) J R
      (Ψ.comp (surround H₀ (s₀+s) (t₀-s))))
    (hV : Circuit ω Λ (Halo.grow Y n) 0 V)
    (hc : ∀ (z : ℂ), ‖z‖ ≤ 1 → ∀ D, Mask.Admissible ω (Halo.grow Y n) D →
      ‖Ψ (tilted H₀ D s₀ t₀ (Mask.duration (Halo.grow Y n)) (z • 1))‖ ≤ c) :
    ‖Ψ (surround H₀ s₀ t₀ V)‖ ≤ diagonalCost he (Halo.grow Y n) q r J (loss T r q) R c := by
  have h₁ := Clears.from_surround (Ω:=Halo.grow Y n) (W:=Ψ.comp (surround H₀ s₀ t₀))
    hk hw.time hr hs hb (fun Z => hf _)
  have hz := hP 0 (left_mem_Icc.mpr (duration_pos _).le)
  rw [add_zero,sub_zero] at hz
  exact (tilted_tests hk hf hw.time hr hs hu hP hc).no_transport hw hR ht ha h₁.1 h₁.2
    (hz.narrow le_rfl le_rfl (Nat.le_succ _)) hV


end Charge
end Hubbard.Electron

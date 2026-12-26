module

public import Hubbard.MaskedGap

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



/-- A moving insertion inside the interval on which the diagonal field is
applied. Its suffix follows a prescribed path of diagonal contractions. -/
structure MaskedInterval (he : Even (L+3)) (ω : Ordering (Site L)) (Ω : Finset (Site L))
    (t T r e δ : ℝ) (q : ℕ) (Gm : ℝ → Operator (Site L))
    (Z : ℝ → Operator (Site L) →L[ℝ] E) : Prop where
  bound : ∀ s ∈ Icc 0 t, ∀ d B, Circuit ω (squareBox he) Ω d B → ‖Z s B‖ ≤ 1
  clean : ∀ s ∈ Icc 0 t, Clears he ω Ω T r δ q (backwards (Z s))
  evolve : ∀ v ∈ Icc 0 t, ∀ s ∈ Icc 0 v, ∀ d B, Circuit ω (squareBox he) Ω d B →
    HasDerivAt (fun z => Z z (B * Gm (v-z))) (Z s (bracket (K he ω r e) (B * Gm (v-s)))) s


variable [CompleteSpace E]

theorem MaskedInterval.merge (h : MaskedInterval he ω (Halo.grow Y (n+(q+q))) t T r e δ q Gm Z)
    (hg : MaskPath (Halo.grow Y n) t Gm)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+q)) t r J δ R q)
    (hs : Priced he ω Y n d 0 q J (R/2) (Z 0)) :
    ∀ s ∈ Icc 0 t, Priced he ω Y n d 0 (q+q) J R (Z s) := by
  let P (j : ℕ) := j < q+q → ∀ s ∈ Icc 0 t, ∀ k ≤ d+j, ∀ B,
    Circuit ω Λ (Halo.grow Y (n+j)) k B → ‖Z s B‖ ≤ J^j * R
  have hJ := zero_le_one.trans hw.scale
  have base (j : ℕ) (hj : q ≤ j) : P j := by
    intro hu s hv k hk B hB
    refine (h.bound s hv _ _ (hB.mono (Halo.grow_mono _ (by omega)))).trans
      (ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw.scale hj) hR))
  have all (j : ℕ) : P j := by
    refine Nat.strong_decreasing_induction (P:=P) ⟨q,fun m h => base m h.le⟩ ?_ j
    intro l ih
    by_cases hu : q ≤ l
    · exact base l hu
    intro hl s hv k hk B hB
    have hM := le_mul_of_one_le_left hR (one_le_pow₀ (n:=l) hw.scale)
    have hS := Halo.grow_mono Y (show n+l ≤ n+(q+q) by omega)
    have hG := hg.mono (Halo.grow_mono Y (show n ≤ n+l by omega))
    have hB' := (Circuit.mask (.clean _)).prefix hB rfl
    have hstep : ∀ u ∈ Icc 0 s, Priced he ω Y (n+l) k 1 q J (J^l * R) (Z u) := by
      intro u hU z hz hn i hi C hC
      rw [Nat.add_assoc] at hC
      rw [← mul_assoc,← pow_add,Nat.add_comm z l]
      exact ih (l+z) (by omega) (by omega) u ⟨hU.1,hU.2.trans hv.2⟩ i (by omega) C hC
    have h₁ := masked_gap hv hw (hR.trans hM) hG hB ((h.clean s hv).mono hS)
      (fun u hu => h.evolve s hv u hu _ _ (hB'.mono hS)) hstep
    have h₂ := ha _ (Halo.grow_mono _ (show n+l ≤ n+q by omega)) _ hM
    have h₃ := hs l (Nat.zero_le _) (by omega) k hk _ (hB'.mul (.mask (hG.mask s hv)))
    exact h₁.trans ((add_le_add h₃ h₂).trans_eq (by ring))
  exact fun s hv j _ hj => all j hj s hv


end Charge
end Hubbard.Electron

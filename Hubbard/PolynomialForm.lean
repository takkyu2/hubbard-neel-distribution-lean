module

public import Hubbard.Choice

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

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]
open Choice

variable {L H n M b j : ℕ} (he : Even (L+3)) {t B h A : ℝ}
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)

/-- Explicit scale conditions for the form estimate in units of the repulsion. -/
structure Allows (H n M b j : ℕ) (A t h B : ℝ) : Prop where
  weight : 0 ≤ A
  hop : 0 < t
  small : t ≤ 1
  factor : 2*(M+1:ℝ) ≤ B
  strength : 0 ≤ h
  first : loss H n A t B ≤ h
  tail : 4*price H n A t B ≤ h*8^j
  sites : 6*(h*price H n A t B*b)*(M+1)*(((2*j+1:ℕ)^2:ℕ):ℝ) ≤ 1

theorem polynomial_form (par : Allows H n M b j A t h B)
    {ψ : Ket (Site L)} (hg : Ground Λ ω t 1 ψ)
    (T : I → Finset (Site L)) (Z : I → Operator (Site L))
    (hz : ∀ i, FamilyCost Λ (T i) H A (Z i))
    (hb : ∀ x, (labels T x).card ≤ b) (hm : ∀ i, (T i).card ≤ M)
    {φ : Ket (Site L)} (hf : Half ω φ) (hn : mass φ = 1) :
    h * |(ev φ (Complex.I • ∑ i, Z i)).re| ≤
      (Fintype.card I)*h^2*fee M b (price H n A t B) +
        (1/(640*B)) * (energy Λ ω t 1 φ - energy Λ ω t 1 ψ) := by
  have hB : 1 ≤ B := by linarith [par.factor,Nat.cast_nonneg (α:=ℝ) M]
  have hp : 0 < B := zero_lt_one.trans_le hB
  have hw := price_nonneg H n par.weight par.hop hp
  have hl := loss_nonneg H n par.weight par.hop hp
  have hc := valid H n par.hop par.small par.factor par.strength hw hl par.sites
  have ha := mesh H n par.hop par.small hB
  have hs := (step_lt H n hB).le.trans (width_le H n)
  have hv := form he hc hg T Z
    (fun i => family he _ ha par.hop par.small (small H) hs (hz i)) hb hm hf hn
  refine hv.trans (add_le_add (base _ par.strength hw par.first par.tail)
    (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hg.2.2 φ hn hf))))
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (duration H n hp) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by field_simp; norm_num)

end Cube
end Record
end Hubbard.Electron

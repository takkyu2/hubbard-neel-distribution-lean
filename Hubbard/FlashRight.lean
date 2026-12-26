module

public import Hubbard.SpurHeat
public import Hubbard.HeatRead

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



def seatCost (N : ℕ) (ξ c : ℝ) := 3 * flashCost N c / (2*ξ^2)

theorem Flashes.estimate (hf : Flashes he ω (Halo.grow Y (n+N+1)) ξ r e c x₀ y₀ W)
    (hξ : 0 < ξ) (hb : 2*ξ * kickCost (Halo.grow Y (n+N+1)) r ≤ 1)
    (hx : x₀ ∈ Halo.grow Y n) (hy : y₀ ∈ Halo.grow Y n) :
    ‖W (seat ω x₀ y₀)‖ ≤ seatCost N ξ c := by
  rw [seatCost,le_div_iff₀' (by positivity)]
  exact hf.seat_bound hξ.le hb le_rfl hx hy



/-- Evaluate a sample of a transport residual with a resolved field of
duration ξ z lying to the left of the time gap. -/
def burstSample (H D B : Operator X) (a t b u ξ s z : ℝ) :=
  heat H (a-t-ξ*z) * heat (H+D) (ξ*z) * (heat H (t+u*s) * B * heat H (b+u-u*s))

set_option maxHeartbeats 600000 in
theorem movingRight_spur (hk : (H₀).PosSemidef) (hΨ : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (hξ : 0 < ξ) (hs : 2*ξ+t ≤ s₀) (ht : 0 ≤ t) (hu : 0 ≤ u) (hz : 0 ≤ t₀)
    (hb : 2*ξ * kickCost (Halo.grow Y (n+N+1)) r ≤ 1)
    (hx : x₀ ∈ Halo.grow Y n) (hy : y₀ ∈ Halo.grow Y n)
    (hV : ‖V‖ ≤ 1) (hv : v ∈ Icc 0 1)
    (hc : ∀ D, Duo ω x₀ y₀ D → ∀ z ∈ Icc 0 2,
      ‖Ψ (burstSample H₀ D V s₀ t t₀ u ξ v z)‖ ≤ c) :
    ‖Ψ (movingRight H₀ (seat ω x₀ y₀) s₀ t t₀ u v V)‖ ≤ seatCost N ξ c := by
  let B := heat H₀ (t+u*v) * V * heat H₀ (t₀+u-u*v)
  have h₁ := mul_le_of_le_one_right hu hv.2
  have h₂ : ‖B‖ ≤ 1 :=
    (Bound.mul (Bound.mul (contraction_time hk (add_nonneg ht (mul_nonneg hu hv.1))) hV)
      (contraction_time hk (by linarith : 0 ≤ t₀+u-u*v))).trans (by norm_num)
  let Φ := Ψ.comp ((ContinuousLinearMap.mul ℝ _).flip B)
  have hΦ (A) : ‖Φ A‖ ≤ ‖A‖ := (hΨ (A*B)).trans
    ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg A) h₂))
  rw [seatCost,le_div_iff₀' (by positivity)]
  rw [movingRight_apply]
  change 2*ξ^2 * ‖Φ (heat H₀ (s₀-t) * seat ω x₀ y₀)‖ ≤ _
  refine spur_seat hk hΦ hξ.le (by linarith : 2*ξ ≤ s₀-t) hb hx hy ?_
  intro D hD z hz
  exact hc D hD z hz


end Charge
end Hubbard.Electron

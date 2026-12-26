module

public import Hubbard.FlashRight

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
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


theorem heat_pulse
    (hk : (H₀).PosSemidef) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (hl : T+t ≤ s₀) (hs₀ : 2*ξ+t ≤ s₀) (hu : T ≤ t₀) (hv : T ≤ t)
    (hr : |r| * price 24 q ≤ 1/8)
    (hw : Window T r J (loss T r q) q) (hR : 0 ≤ R) (ht : 1 ≤ J^q * R)
    (ha : Affordable he (Halo.grow Y (n+4*q)) t r J (loss T r q) R q)
    (hs : Priced he ω Y n (d+1) 1 (3*q) J R (Ψ.comp (surround H₀ s₀ (t₀+u))))
    (hV : Circuit ω Λ (Halo.grow Y n) (d+1) V)
    (hb : Budget N T P r u) (hp : price 24 (N+1) ≤ P)
    (hm : 32*(((Halo.grow Y (n+N)).card+2*N:ℕ):ℝ) ≤ P) (hn : 1 ≤ N)
    (hT : Real.exp (-T) ≤ burst r J q)
    (hξ : 0 < ξ) (hK : 2*ξ * kickCost (Halo.grow Y (n+N+1)) r ≤ 1)
    (hc : ∀ x ∈ Halo.grow Y n, ∀ y ∈ Halo.grow Y n, 0 < multiplicity Λ x y →
      ∀ B, Circuit ω Λ (Halo.grow Y n) d B → Aligned B →
      ∀ z ∈ Icc 0 1, ∀ D, Duo ω x y D → ∀ v ∈ Icc 0 2,
        ‖Ψ (burstSample H₀ D B s₀ t t₀ u ξ z v)‖ ≤ c) :
    2*(u*r^2) * ‖Ψ (surround H₀ s₀ (t₀+u) V)‖ ≤
      readCost he Y n N q u t r J (loss T r q) R + Grid.fee N * seatCost N ξ c := by
  refine heat_descend hk hf hl hu hv hr hw hR ht ha hs hV hb hp hm hn hT ?_
  intro x hx y hy hyx B hB hA z hz
  exact movingRight_spur hk hf hξ hs₀ (hw.time.trans hv) hb.slow (hw.time.trans hu)
    hK hx hy hB.boundary.2.1 hz (hc x hx y hy hyx B hB hA z hz)


end Charge
end Hubbard.Electron

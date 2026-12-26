module

public import Hubbard.PricedTail
public import Hubbard.HopPath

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



/-- Geometric weight for n layers of extra support and d down-spin moves. -/
def tariff (α β : ℝ) (n d : ℕ) := α^(n+d)*β

theorem tariff_lower (hα : 1 ≤ α) (hβ : 0 ≤ β) (n d : ℕ) :
    β ≤ tariff α β n d := le_mul_of_one_le_left hβ (one_le_pow₀ hα)

theorem tariff_large (hα : 1 ≤ α) (hβ : 0 ≤ β) (hs : 1 ≤ α^q * β)
    (h : q ≤ n+d) : 1 ≤ tariff α β n d :=
  hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα h) hβ)

theorem tariff_shift (hα : 1 ≤ α) (hβ : 0 ≤ β) (h : m ≤ d+l) :
    tariff α β (n+l) m ≤ (α^2)^l * tariff α β n d := by
  unfold tariff
  rw [← pow_mul,← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα (by omega)) hβ

theorem tariff_prev (hα : 1 ≤ α) (β : ℝ) (n d : ℕ) :
    tariff α β n d = tariff α β n (d+1) / α := by
  rw [eq_div_iff (by linarith : α ≠ 0)]
  unfold tariff
  rw [← Nat.add_assoc,pow_succ]
  ring



/-- A displacement of a sample consumes one unit of reserve.  Higher
generations also use only one unit, even when several layers are added. -/
def Covered (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (q : ℕ) (α β : ℝ) (Live : ℕ → (Operator (Site L) →L[ℝ] E) → Prop) (k : ℕ) :=
  ∀ n ≤ 4*q, ∀ d, q ≤ n+d ∨ 2*q+d ≤ 2*n+k →
    ∀ W, Live k W → ∀ V, Circuit ω (squareBox he) (Halo.grow Y n) d V →
      ‖W V‖ ≤ tariff α β n d

theorem Covered.price (h : Covered he ω Y q α β Live k) (hα : 1 ≤ α) (hβ : 0 ≤ β)
    (hn : n < q) (hk : 2*q+d ≤ 2*n+(k+1))
    (hW : Live k W) : Priced he ω Y n d 1 (3*q) (α^2) (tariff α β n d) W := by
  intro l hl hu m hm V hV
  exact (h (n+l) (by omega) m (Or.inr (by omega)) W hW V hV).trans (tariff_shift hα hβ hm)



structure Reduction (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L))
    (q : ℕ) (α β : ℝ) (Live : ℕ → (Operator (Site L) →L[ℝ] E) → Prop) : Prop where
  unit : ∀ {k W}, Live k W → ∀ {d V}, Circuit ω (squareBox he) (Halo.grow Y (4*q)) d V →
    ‖W V‖ ≤ 1
  forget : ∀ {k W}, Live (k+1) W → Live k W
  diagonal : ∀ {k W}, k+1 ≤ 3*q → Live (k+1) W → ∀ {n}, n < q → ∀ {R : ℝ}, β ≤ R →
    (∀ W', Live k W' → Priced he ω Y n 0 1 (3*q) (α^2) R W') →
    ∀ {V}, Circuit ω (squareBox he) (Halo.grow Y n) 0 V → ‖W V‖ ≤ R
  pulse : ∀ {k W}, k+1 ≤ 3*q → Live (k+1) W → ∀ {n d}, n < q → ∀ {R : ℝ}, β ≤ R →
    Priced he ω Y n (d+1) 1 (3*q) (α^2) R W →
    (∀ W', Live k W' → ∀ B, Circuit ω (squareBox he) (Halo.grow Y n) d B → ‖W' B‖ ≤ R / α) →
    ∀ {V}, Circuit ω (squareBox he) (Halo.grow Y n) (d+1) V → ‖W V‖ ≤ R

theorem Reduction.covered (h : Reduction he ω Y q α β Live)
    (hα : 1 ≤ α) (hβ : 0 ≤ β) (hs : 1 ≤ α^q * β)
    (hk : k ≤ 3*q) : Covered he ω Y q α β Live k := by
  have h₀ {m n d : ℕ} {V : Operator (Site L)} {W : Operator (Site L) →L[ℝ] E} (hn : n ≤ 4*q) (hnd : q ≤ n+d) (hW : Live m W)
      (hV : Circuit ω Λ (Halo.grow Y n) d V) : ‖W V‖ ≤ tariff α β n d :=
    (h.unit hW (hV.mono (Halo.grow_mono Y hn))).trans (tariff_large hα hβ hs hnd)
  induction k with
  | zero =>
    intro n hn d hr W hW V hV
    exact h₀ hn (by omega) hW hV
  | succ k ih =>
    intro n hn d hr W hW V hV
    by_cases hu : q ≤ n+d
    · exact h₀ hn hu hW hV
    have hstep := ih (by omega)
    have hP := fun {W} (hW : Live k W) =>
      hstep.price (n:=n) (d:=d) hα hβ (by omega) (by omega) hW
    cases d with
    | zero => exact h.diagonal hk hW (by omega) (tariff_lower hα hβ _ _) (fun _ => hP) hV
    | succ d =>
      refine h.pulse hk hW (by omega) (tariff_lower hα hβ _ _) (hP (h.forget hW)) ?_ hV
      intro W' hW' B hB
      rw [← tariff_prev hα]
      exact hstep n hn d (Or.inr (by omega)) W' hW' B hB



theorem Reduction.apply (h : Reduction he ω Y q α β Live)
    (hα : 1 ≤ α) (hβ : 0 ≤ β) (hs : 1 ≤ α^q * β)
    (hW : Live (3*q) W) (hV : Circuit ω Λ Y d V) : ‖W V‖ ≤ α^d*β := by
  have hh := h.covered hα hβ hs le_rfl 0 (Nat.zero_le _) d (by omega) W hW V
    (hV.mono (Halo.self Y 0))
  simpa only [tariff,Nat.zero_add] using hh



theorem Reduction.current (h : Reduction he ω Y q α β Live)
    (hα : 1 ≤ α) (hβ : 0 ≤ β) (hs : 1 ≤ α^q * β)
    (hW : Live (3*q) W) (hV : Current.Walk Λ (↑Y) x₀ y₀ d) :
    ‖W (Current.twist ω x₀ y₀)‖ ≤ (2*α)^d*β := by
  have hh := zero_le_one.trans hα
  rw [mul_pow,mul_assoc]
  exact (travel_current hV).norm_map W.toLinearMap (by positivity) fun m hm _ g =>
    (h.apply hα hβ hs hW g).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα hm) hβ)


end Charge
end Hubbard.Electron

module

public import Hubbard.FlashProbe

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



theorem small_flash (Ω : Finset (Site L)) (hξ : 0 ≤ ξ)
    (hb : 2*ξ * kickCost Ω r ≤ 1) : ξ*2 ≤ 1 := by
  rw [mul_comm]
  have hh : 1 ≤ kickCost Ω r := by
    unfold kickCost
    have : 0 ≤ (Ω.card:ℝ) * (1+32*|r|) := by positivity
    linarith
  exact (le_mul_of_one_le_right (by positivity) hh).trans hb

theorem kick_scale (K D B : Operator X) (s : ℝ) :
    kick K D (s • B) = s • kick K D B := by
  simp only [kick,bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

def flashCost (N : ℕ) (c : ℝ) :=
  flashErr N + Grid.fee N * (flashErr N + Grid.fee N * c)

theorem Flash.second (hf : Flash he ω (Halo.grow Y M) ξ r e D Z)
    (hξ : 0 ≤ ξ) (hb : 2*ξ * kickCost (Halo.grow Y M) r ≤ 1)
    (hn : n+N+1 ≤ M) (hD : Spend ω Λ (Halo.grow Y n) 0 D 2)
    (hc : ∀ s ∈ Icc 0 2, ‖Z s 1‖ ≤ c) :
    ξ^2 * ‖Z 0 (kick H₀ D D)‖ ≤ flashCost N c := by
  have hd : Spend ω Λ (Halo.grow Y n) 0 (ξ • D) 1 :=
    (hD.scale ξ).bound (by rw [abs_of_nonneg hξ];exact small_flash _ hξ hb)
  have hj (v : ℝ) (hv : v ∈ Icc 0 1) :
      ‖Z (0+v) (ξ • D)‖ ≤ flashErr N + Grid.fee N * c := by
    have hg := hf.first hξ hb hv hn hD (Circuit.mask (Mask.Product.one _)).spend
      (fun z hz => hc _ (moved_inside hv hz))
    rw [zero_add,map_smul,norm_smul,Real.norm_of_nonneg hξ]
    simpa only [kick,bracket,mul_one,one_mul,sub_self,zero_sub,map_neg,norm_neg] using hg
  have hs := hf.first hξ hb (left_mem_Icc.mpr zero_le_one) hn hD hd hj
  rwa [kick_scale,map_smul,norm_smul,Real.norm_of_nonneg hξ,← mul_assoc,← pow_two] at hs



inductive Duo (o : Ordering X) (x y : X) : Operator X → Prop where
 | first : Duo o x y (single o x true)
 | second : Duo o x y (single o y false)
 | both : Duo o x y (single o x true + single o y false)

theorem Duo.spend (ha : Duo o x y A) (hx : x ∈ S) (hy : y ∈ S) :
    Spend o G S 0 A 2 := by
  have h₁ : Spend o G S 0 (single o x true) 1 := (Circuit.mask (.single o hx true)).spend
  have h₂ : Spend o G S 0 (single o y false) 1 := (Circuit.mask (.single o hy false)).spend
  cases ha with
  | first => exact h₁.bound (by norm_num)
  | second => exact h₂.bound (by norm_num)
  | both => exact (h₁.add h₂).bound (by norm_num)

theorem duo_difference (K A B : Operator X) (h : Commute A B) :
    kick K A A + kick K B B - kick K (A+B) (A+B) = (2:ℝ) • (A*B) := by
  simp only [kick,bracket,add_mul,mul_add,h.eq.symm]
  rw [show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul]
  abel

theorem duo_bound (W : Operator (Site L) →L[ℝ] E) (K : Operator (Site L))
    (h : ∀ D, Duo ω x₀ y₀ D → ξ^2 * ‖W (kick K D D)‖ ≤ c) :
    2*ξ^2 * ‖W (seat ω x₀ y₀)‖ ≤ 3*c := by
  have hh := congrArg W (duo_difference K _ _ (proj_comm ω x₀ y₀ true false))
  rw [map_sub,map_add,map_smul] at hh
  have hn := norm_sub_le ((W (kick K (single ω x₀ true) (single ω x₀ true))) +
    W (kick K (single ω y₀ false) (single ω y₀ false))) (W (kick K
      (single ω x₀ true + single ω y₀ false) (single ω x₀ true + single ω y₀ false)))
  rw [hh,norm_smul,Real.norm_of_nonneg (by norm_num)] at hn
  have hx := mul_le_mul_of_nonneg_left (hn.trans (add_le_add_left (norm_add_le _ _) _)) (sq_nonneg ξ)
  unfold seat
  linarith only [hx,h _ .first,h _ .second,h _ .both]



def Flashes (he : Even (L+3)) (ω : Ordering (Site L)) (Ω : Finset (Site L))
    (ξ r e c : ℝ) (x y : Site L) (W : Operator (Site L) →L[ℝ] E) : Prop :=
  ∀ D, Duo ω x y D → ∃ Z : ℝ → Operator (Site L) →L[ℝ] E,
    Z 0 = W ∧ Flash he ω Ω ξ r e D Z ∧ ∀ s ∈ Icc 0 2, ‖Z s 1‖ ≤ c

theorem Flashes.seat_bound (hf : Flashes he ω (Halo.grow Y M) ξ r e c x₀ y₀ W)
    (hξ : 0 ≤ ξ) (hb : 2*ξ * kickCost (Halo.grow Y M) r ≤ 1)
    (hn : n+N+1 ≤ M) (hx : x₀ ∈ Halo.grow Y n) (hy : y₀ ∈ Halo.grow Y n) :
    2*ξ^2 * ‖W (seat ω x₀ y₀)‖ ≤ 3 * flashCost N c := by
  refine duo_bound W H₀ fun D hd => ?_
  obtain ⟨Z,hz,hf,hc⟩ := hf D hd
  rw [← hz]
  exact hf.second hξ hb hn (hd.spend hx hy) hc


end Charge
end Hubbard.Electron

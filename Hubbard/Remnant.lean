module

public import Hubbard.PricedTail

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

def burst (r J : ℝ) (q : ℕ) := 4 * (|r| * price (24*J) q)

structure Window (T r J δ : ℝ) (q : ℕ) : Prop where
  time : 0 ≤ T
  scale : 1 ≤ J
  error : 0 ≤ δ
  size : 2 ≤ q
  small : |r| * price (24*J) q ≤ 1/4

def Clears (he : Even (L+3)) (ω : Ordering (Site L)) (Ω : Finset (Site L))
    (T r δ : ℝ) (q : ℕ) (W : Operator (Site L) →L[ℝ] E) : Prop :=
  ∀ p ∈ Ω, ∀ d, ∀ B, Circuit ω (squareBox he) Ω d B →
    ‖W (B * remnant he ω p T r q)‖ ≤ δ



theorem burst_nonneg (r J : ℝ) (q : ℕ) : 0 ≤ burst r J q :=
  mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (price_nonneg ..))

theorem Window.burst_le (hw : Window T r J δ q) : burst r J q ≤ 1 := by
  unfold burst
  linarith [hw.small]

omit [CompleteSpace E] in
theorem Clears.mono (h : Clears he ω Ω T r δ q W) {U : Finset (Site L)} (hu : U ⊆ Ω) :
    Clears he ω U T r δ q W :=
  fun _ hp _ _ hb => h _ (hu hp) _ _ (hb.mono hu)

theorem Clears.drop (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hp : p ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V) (hm : m ≤ q)
    (hs : Priced he ω Y n d m q J R W) :
    ‖W (V * remnant he ω p T r m)‖ ≤ δ + burst r J q ^ m * R := by
  rw [add_comm δ]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (hs.remnant_diff (zero_le_one.trans hw.scale) hR hp hm hw.time hw.small hV)
      (h p hp d V hV))



theorem Clears.defect (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hp : p ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 1 q J R W) :
    ‖W (V * bad p)‖ ≤ δ + burst r J q * R := by
  simpa only [remnant_one,pow_one] using h.drop hw hR hp hV
    (show 1 ≤ q from le_trans (by decide) hw.size) hs

theorem Clears.first_order (h : Clears he ω (Halo.grow Y n) T r δ q W)
    (hw : Window T r J δ q) (hR : 0 ≤ R) (hp : p ∈ Halo.grow Y n)
    (hV : Circuit ω Λ (Halo.grow Y n) d V)
    (hs : Priced he ω Y n d 2 q J R W) :
    ‖W (V * firstResidual he ω p T r)‖ ≤ δ + burst r J q ^ 2 * R := by
  simpa only [remnant_two] using h.drop hw hR hp hV hw.size hs



/-- Reverse the order at the observation point, without conjugating the real target. -/
def backwards (W : Operator (Site L) →L[ℝ] E) :=
  W.comp (starL' ℝ).toContinuousLinearMap

omit [CompleteSpace E] in
theorem backwards_apply (W : Operator (Site L) →L[ℝ] E) (V : Operator (Site L)) :
    backwards W V = W Vᴴ := rfl

omit [CompleteSpace E] in
theorem backwards_back (W : Operator (Site L) →L[ℝ] E) : backwards (backwards W) = W := by
  ext A
  rw [backwards_apply,backwards_apply,Matrix.conjTranspose_conjTranspose]


end Charge
end Hubbard.Electron

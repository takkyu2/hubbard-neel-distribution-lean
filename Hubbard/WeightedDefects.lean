module

public import Hubbard.CoinSelection

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange
namespace IMS
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {Y : Finset X} {A B : Operator X} {t u e : ℝ}
    {p q : Config X} {f g : Config X → ℝ} {ι : Type} [Fintype ι]

namespace Frame
variable (D : Frame o) (v : Ket X)

variable {σ : ι → Config X → ℝ} {w : X → Config X → ℝ} {C : ℝ}

def variation (f : ι → Config X → ℝ) (p q : Config X) := ∑ i, jump (f i) p q

omit [Fintype X] in
theorem variation_nn (f : ι → Config X → ℝ) (p q : Config X) :
    0 ≤ variation f p q := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype X] in
theorem variation_diag (f : ι → Config X → ℝ) (p : Config X) :
    variation f p p = 0 := by simp [variation,jump]

structure Regular (G : Lattice X) (w : X → Config X → ℝ) (C : ℝ) : Prop where
  range : ∀ i p, Coin.Valid (w i p)
  localCost : Fits G (variation w) C w

theorem Regular.trial_fits (h : Regular G w C) :
    Fits G (variation (trial w)) (2*C) w := by
  intro i a p q hs
  rw [abs_of_nonneg (variation_nn ..),mul_assoc 2 C,mul_assoc 2]
  have he := h.localCost i a p q hs
  rw [abs_of_nonneg (variation_nn ..)] at he
  exact (trial_cost h.range p q).trans (mul_le_mul_of_nonneg_left he (by norm_num))

def E (G : Lattice X) (o : Ordering X) (t u e : ℝ) (v : Ket X) :=
  (ev v (Current.shifted G o t u e)).re

theorem localized (h : (Current.shifted G o t u e).PosSemidef) (hu : 0 < u)
    (hn : ∀ p, ∑ a, σ a p ^ 2 = 1)
    (hf : Fits G (variation σ) C w) :
    ∑ a, E G o t u e (D.wave v (σ a)) ≤ E G o t u e v +
      (u/16 * D.loss v w + 4096*C^2*(t^2/u)*D.coverage v w) := by
  simp only [E,D.partition v h.isHermitian.eq σ hn]
  rw [sub_eq_add_neg,← neg_div]
  exact add_le_add le_rfl (D.dissipation v hu t e (variation_diag σ) hf)

theorem regular_of_changes (h : ∀ i p, Coin.Valid (w i p)) (hc : 0 ≤ C)
    (hb : ∀ i a p q, Step i (G.next i a) p q → variation w p q ≤ C * w i p^2) :
    Regular G w C := by
  refine ⟨h,fun i a p q hs => ?_⟩
  rw [abs_of_nonneg (variation_nn ..)]
  have hv : variation w p q = variation w q p :=
    Finset.sum_congr rfl fun j _ => by rw [jump,jump,sub_sq_comm]
  rcases le_total (w i p) (w i q) with hl|hl
  · refine (hb i a p q hs).trans ?_
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg hc (h i p).1)
  rw [hv]
  refine (hb i a q p hs.symm).trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc) (h i q).1

variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {S : Finset (Site L)} {φ : Ket (Site L)} {s : Config (Site L) → ℝ} {b : ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

/-- The assumptions (22.2) are needed only through their symmetric
two-configuration bound. -/
theorem weighted (D : Frame ω) (h : (Current.shifted Λ ω t u e).PosSemidef) (hu : 0 < u)
    {w : Site L → Config (Site L) → ℝ} (hw : Regular Λ w C) :
    u * D.loss φ w ≤ 8 * E Λ ω t u e φ +
      (8192+131072*C^2)*(t^2/u)*D.coverage φ w := by
  have ht := D.localized φ h hu (trial_sum hw.range) hw.trial_fits
  have hz := Finset.sum_le_sum (s:=Finset.univ) (fun q _ =>
    Cut.deletion he ω (D.wave φ (trial w q)) (pick q) h hu)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, mul_assoc (1024*(t^2/u)),
    trial_loss _ _ hw.range,trial_coverage _ _ hw.range] at hz
  have hn : 0 ≤ E Λ ω t u e φ := h.re_dotProduct_nonneg _
  have hs := D.coverage_nonneg φ w
  have h₀ : 0 ≤ (t^2/u)*D.coverage φ w := by positivity
  have h₁ : 0 ≤ C^2*(t^2/u)*D.coverage φ w := by positivity
  unfold E at *
  linarith only [hn,h₀,h₁,ht,hz]

theorem decisions (D : Frame ω) (h : (Current.shifted Λ ω t u e).PosSemidef) (hu : 0 < u)
    {w : Site L → Config (Site L) → ℝ} (hw : Regular Λ w C)
    {σ : ι → Config (Site L) → ℝ} (hn : ∀ p, ∑ a, σ a p ^ 2 = 1)
    (hf : Fits Λ (variation σ) b w) :
    ∑ a, E Λ ω t u e (D.wave φ (σ a)) ≤ 2 * E Λ ω t u e φ +
      (512+8192*C^2+4096*b^2)*(t^2/u)*D.coverage φ w := by
  have hl : 0 ≤ E Λ ω t u e φ := h.re_dotProduct_nonneg _
  linarith only [hl,D.localized φ h hu hn hf,D.weighted (φ:=φ) h hu hw]

end Frame

end IMS
end Hubbard.Electron

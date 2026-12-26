module

public import Hubbard.WeightedDefects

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

variable {J : Type} [Fintype J] {a : J → ℝ} {W : J → X → Config X → ℝ} {C : ℝ}

def length (f : J → ℝ) := Real.sqrt (∑ j, f j ^ 2)

theorem length_sq (f : J → ℝ) : length f ^ 2 = ∑ j, f j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cross (f g : J → ℝ) : (∑ j, f j*g j) ≤ length f * length g :=
  Real.sum_mul_le_sqrt_mul_sqrt ..

theorem reverse (f g : J → ℝ) : (length f - length g)^2 ≤ ∑ j, (f j-g j)^2 := by
  simp only [sub_sq,length_sq,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum]
  linarith [cross f g]

def combined (a : J → ℝ) (W : J → X → Config X → ℝ) (i : X) (p : Config X) :=
  length fun j => a j * W j i p

omit [Fintype X] in
theorem combined_sq (a : J → ℝ) (W : J → X → Config X → ℝ) (i : X) (p : Config X) :
    combined a W i p ^ 2 = ∑ j, a j ^ 2 * W j i p ^ 2 := by
  simp only [combined,length_sq,mul_pow]

theorem combined_delta (a : J → ℝ) (W : J → X → Config X → ℝ) (p q : Config X) :
    variation (combined a W) p q ≤ ∑ j, a j^2 * variation (W j) p q := by
  simp only [variation,jump,Finset.mul_sum,combined]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simpa only [← mul_sub,mul_pow] using
    reverse (fun j => a j * W j i p) (fun j => a j * W j i q)

theorem combined_valid (ha : ∑ j, a j^2 ≤ 1) (h : ∀ j, Regular G (W j) C) (i : X) (p : Config X) :
    Coin.Valid (combined a W i p) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rw [combined_sq]
  apply (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    ((h j).range i p).2 (sq_nonneg (a j)))).trans
  rw [← Finset.sum_mul]
  linarith

theorem combined_regular (ha : ∑ j, a j^2 ≤ 1) (h : ∀ j, Regular G (W j) C)
    (hc : 0 ≤ C) : Regular G (combined a W) C := by
  refine ⟨combined_valid ha h,fun i l p q hs => ?_⟩
  rw [abs_of_nonneg (variation_nn ..)]
  refine (combined_delta a W p q).trans ?_
  have he := mul_le_mul_of_nonneg_left
    (cross (fun j => a j*W j i p) (fun j => a j*W j i q)) hc
  rw [Finset.mul_sum] at he
  rw [mul_assoc]
  refine le_trans ?_ he
  apply Finset.sum_le_sum
  intro j _
  have ht := (h j).localCost i l p q hs
  rw [abs_of_nonneg (variation_nn ..)] at ht
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by ring)

theorem combined_coverage (a : J → ℝ) (W : J → X → Config X → ℝ) :
    D.coverage v (combined a W) = ∑ j, a j^2 * D.coverage v (W j) := by
  simp only [coverage,D.mass_wave,combined_sq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

omit [Fintype X] in
theorem variation_fits {f : ι → Config X → ℝ} {b : ℝ} {w : X → Config X → ℝ}
    (hw : ∀ i p, 0 ≤ w i p) (hb : 0 ≤ b)
    (hf : ∀ i l p q, Step i (G.next i l) p q → variation f p q ≤ b*w i p^2) :
    Fits G (variation f) b w := by
  intro i l p q hs
  rw [abs_of_nonneg (variation_nn ..)]
  have hv : variation f p q = variation f q p :=
    Finset.sum_congr rfl fun j _ => by rw [jump,jump,sub_sq_comm]
  rcases le_total (w i p) (w i q) with hl|hl
  · refine (hf i l p q hs).trans ?_
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg hb (hw i p))
  rw [hv]
  refine (hf i l q p hs.symm).trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hb) (hw i q)

variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {S : Finset (Site L)} {φ : Ket (Site L)} {s : Config (Site L) → ℝ} {b : ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

/-- The many-weight form of (22.6). The normalization Σa²≤1 is common
to the whole family. An overall factor can be put into b. -/
theorem many_decisions (D : Frame ω) (h : (Current.shifted Λ ω t u e).PosSemidef)
    (hu : 0 < u) {W : J → Site L → Config (Site L) → ℝ}
    (ha : ∑ j, a j^2 ≤ 1) (hw : ∀ j, Regular Λ (W j) C) (hc : 0 ≤ C)
    {σ : ι → Config (Site L) → ℝ} (hn : ∀ p, ∑ k, σ k p ^ 2 = 1) (hb : 0 ≤ b)
    (hf : ∀ i l p q, Step i ((squareBox he).next i l) p q →
      variation σ p q ≤ b*∑ j, a j^2 * W j i p ^ 2) :
    ∑ k, E Λ ω t u e (D.wave φ (σ k)) ≤ 2 * E Λ ω t u e φ +
      (512+8192*C^2+4096*b^2)*(t^2/u)*(∑ j, a j^2 * D.coverage φ (W j)) := by
  rw [← combined_coverage]
  refine D.decisions h hu (combined_regular ha hw hc) hn
    (variation_fits (fun _ _ => Real.sqrt_nonneg _) hb ?_)
  simp only [combined_sq]
  exact hf

end Frame

end IMS
end Hubbard.Electron

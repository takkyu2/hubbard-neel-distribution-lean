module

public import Hubbard.LogOdds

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

variable {Y₀ : ι → Finset X} {a₀ : ι → ℝ} {l : ι → Config X → ℝ} {B₀ H₀ : ℝ}

def incident (Y : ι → Finset X) (a : ι → ℝ) (i : X) (j : ι) :=
  if i ∈ Y j then a j else 0

def envelope (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Config X → ℝ)
    (i : X) (p : Config X) :=
  length fun j => incident Y a i j * flag (l j p) true

structure Budget (G : Lattice X) (Y : ι → Finset X) (a : ι → ℝ)
    (l : ι → Config X → ℝ) (B H : ℝ) : Prop where
  positive : 0 ≤ B
  site : ∀ i, ∑ j, incident Y a i j ^ 2 ≤ 1/2
  space : ∀ j, ((Y j).card:ℝ)*a j^2 ≤ B
  cost : ∀ i d p q, Step i (G.next i d) p q → ∀ j, |l j p-l j q| ≤ 1 ∧
    (l j p-l j q)^2 ≤ H^2 * incident Y a i j ^ 2

omit [Fintype X] in
theorem envelope_sq (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Config X → ℝ)
    (i : X) (p : Config X) :
    envelope Y a l i p ^ 2 = ∑ j, incident Y a i j ^ 2 * probability (l j p) := by
  simp only [envelope,length_sq,mul_pow,probability]

theorem prob_bounds (x : ℝ) : 0 ≤ probability x ∧ probability x ≤ 1 := by
  have h := flag_sq x
  rw [Fintype.sum_bool] at h
  exact ⟨sq_nonneg _,(le_add_of_nonneg_right (sq_nonneg _)).trans_eq h⟩

omit [Fintype ι] in
theorem incident_area (Y : ι → Finset X) (a : ι → ℝ) (j : ι) :
    ∑ i, incident Y a i j ^ 2 = ((Y j).card:ℝ) * a j^2 := by
  simp only [incident,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]

omit [Fintype X] in
theorem Budget.valid (h : Budget G Y₀ a₀ l B₀ H₀) (i : X) (p : Config X) :
    Coin.Valid (envelope Y₀ a₀ l i p) := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rw [envelope_sq]
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right
    (sq_nonneg _) (prob_bounds _).2).trans (h.site i)

omit [Fintype X] in
theorem Budget.flags (h : Budget G Y₀ a₀ l B₀ H₀) {d : Bool}
    (hs : Step i (G.next i d) p q) :
    variation (Frame.flags l) p q ≤ 4*H₀^2*envelope Y₀ a₀ l i p^2 := by
  rw [envelope_sq,Finset.mul_sum]
  have hk := h.cost i d p q hs
  refine (flags_delta (fun j => (hk j).1)).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_assoc (4*H₀^2),mul_assoc 4 (H₀^2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hk j).2 (by norm_num)) (prob_bounds _).1

theorem envelope_delta (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Config X → ℝ)
    (p q : Config X) :
    variation (envelope Y a l) p q ≤
      ∑ j, (((Y j).card:ℝ)*a j^2) * (flag (l j p) true - flag (l j q) true)^2 := by
  unfold variation
  refine le_trans (b:=∑ i : X, ∑ j, incident Y a i j ^ 2 *
    (flag (l j p) true - flag (l j q) true)^2) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    simpa only [jump,envelope,← mul_sub,mul_pow] using
      reverse (fun j => incident Y a i j * flag (l j p) true)
        (fun j => incident Y a i j * flag (l j q) true)
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,incident_area,le_refl]

theorem Budget.regular (h : Budget G Y₀ a₀ l B₀ H₀) :
    Regular G (envelope Y₀ a₀ l) (4*B₀*H₀^2) := by
  apply regular_of_changes h.valid (by have := h.positive;positivity)
  intro i d p q hs
  rw [envelope_sq,Finset.mul_sum]
  refine (envelope_delta _ _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hk := h.cost i d p q hs j
  have h₁ := flag_bound hk.1
  rw [Fintype.sum_bool] at h₁
  have h₂ := (le_add_of_nonneg_right (sq_nonneg _)).trans h₁
  refine (mul_le_mul (h.space j) h₂ (sq_nonneg _) h.positive).trans ?_
  have hz := mul_le_mul_of_nonneg_left hk.2
    (show 0 ≤ 4*B₀*probability (l j p) from mul_nonneg
      (mul_nonneg (by norm_num) h.positive) (prob_bounds _).1)
  linarith only [hz]

def bill (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Config X → ℝ) (p : Config X) :=
  ∑ j, (((Y j).card:ℝ)*a j^2) * probability (l j p)

theorem coverage_bill (Y : ι → Finset X) (a : ι → ℝ) (l : ι → Config X → ℝ) :
    D.coverage v (envelope Y a l) = ∑ p, bill Y a l p * D.amplitude v p ^ 2 := by
  simp only [coverage,D.mass_wave,envelope_sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul,Finset.sum_comm]
  simp only [← Finset.sum_mul,incident_area,bill]

variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {S : Finset (Site L)} {φ : Ket (Site L)} {s : Config (Site L) → ℝ} {b : ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

def penalty (B H : ℝ) := 512 + 8192*(4*B*H^2)^2 + 4096*(4*H^2)^2

theorem localize_flags (D : Frame ω) (h : (Current.shifted Λ ω t u e).PosSemidef) (hu : 0 < u)
    {Y : ι → Finset (Site L)} {l : ι → Config (Site L) → ℝ}
    (hb : Budget Λ Y a₀ l B₀ H₀) :
    ∑ r, E Λ ω t u e (D.wave φ (flags l r)) ≤
      2*E Λ ω t u e φ + penalty B₀ H₀ * (t^2/u) *
        (∑ p, bill Y a₀ l p * D.amplitude φ p ^ 2) := by
  rw [← coverage_bill]
  refine D.decisions (b:=4*H₀^2) h hu hb.regular (flags_norm l)
    (variation_fits (fun i p => (hb.valid i p).1) (by positivity) ?_)
  exact fun _ _ _ _ hs => hb.flags hs

end Frame

end IMS
end Hubbard.Electron

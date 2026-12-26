module

public import Hubbard.LocalizeBonds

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

theorem portion_nn (i : X) (p : Config X) : 0 ≤ D.portion v i p := norm_nonneg _
theorem amplitude_nn (p : Config X) : 0 ≤ D.amplitude v p := norm_nonneg _

theorem entry_cost (h : i ≠ j) (p q : Config X) :
    |D.element v (transfer o i j) p q| ≤
      4 * (D.portion v i p * D.amplitude v q + D.portion v i q * D.amplitude v p) := by
  let T := transfer o i j
  have ha := Bound.product v (D.P p * bad i) (T * D.P q)
  have hb := Bound.product v (D.P p * T) (bad i * D.P q)
  have ht (p) : ‖Bound.vector (T *ᵥ (D.P p *ᵥ v))‖ ≤ 4 * D.amplitude v p :=
    (Bound.vec_mul _ _).trans (mul_le_mul_of_nonneg_right (transfer_norm o i j) (norm_nonneg _))
  rw [Matrix.conjTranspose_mul,D.adj,bad_adj,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at ha
  rw [Matrix.conjTranspose_mul,D.adj,show Tᴴ = T from transfer_adj o i j,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hb
  have he : D.P p * T * D.P q =
      D.P p * bad i * (T * D.P q) + D.P p * T * (bad i * D.P q) := by
    conv_lhs => rw [← show bad i * T + T * bad i = T from transfer_flip o h]
    simp only [mul_add,add_mul,mul_assoc]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [he,ev_add]
  refine (norm_add_le _ _).trans ((add_le_add
    (ha.trans (mul_le_mul_of_nonneg_left (ht q) (norm_nonneg _)))
    (hb.trans (mul_le_mul_of_nonneg_right (ht p) (norm_nonneg _)))).trans_eq ?_)
  unfold portion
  ring

def price (t u C : ℝ) (i : X) (f : Config X → ℝ) (p : Config X) :=
  u/128 * (f p * D.portion v i p)^2 + 512*C^2 * (t^2/u) * (f p * D.amplitude v p)^2

theorem price_nn (hu : 0 < u) (t C : ℝ) (i : X) (f : Config X → ℝ) (p : Config X) :
    0 ≤ D.price v t u C i f p := by unfold price;positivity

theorem price_term (hu : 0 < u) (t C a b : ℝ) :
    |t| * (4*C*a*b) ≤ u/128 * a^2 + 512*C^2 * (t^2/u)*b^2 := by
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,← mul_assoc u _ (b^2),mul_left_comm u _ (t^2/u),mul_div_cancel₀ _ hu.ne']
  rw [← sq_abs t]
  nlinarith only [sq_nonneg (u*a-256*C*|t| * b)]

variable {F : Config X → Config X → ℝ} {C b : ℝ} {w : X → Config X → ℝ}

theorem entry_price (hu : 0 < u) (t : ℝ) (h : i ≠ j)
    (hF : |F p q| ≤ C*f p*f q) :
    t * (F p q * D.element v (transfer o i j) p q) ≤
      D.price v t u C i f p + D.price v t u C i f q := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hF (D.entry_cost v h p q)
    (abs_nonneg _) ((abs_nonneg _).trans hF)) (abs_nonneg t)).trans ?_
  have hx := price_term hu t C (f p * D.portion v i p) (f q * D.amplitude v q)
  have hy := price_term hu t C (f q * D.portion v i q) (f p * D.amplitude v p)
  unfold price
  linarith only [hx,hy]

theorem price_sum (t u C : ℝ) (i : X) (f : Config X → ℝ) :
    ∑ p, D.price v t u C i f p = u/128 * (ev (D.wave v f) (bad i)).re +
      512*C^2 * (t^2/u) * mass (D.wave v f) := by
  simp only [price,mul_pow,Finset.sum_add_distrib,← Finset.mul_sum,D.bad_wave,D.mass_wave]

theorem pair_price (hu : 0 < u) (t : ℝ) (h : i ≠ j)
    (hF : ∀ p q, Step i j p q → |F p q| ≤ C*f p*f q) :
    t * D.pair v (transfer o i j) F ≤
      8 * (u/128 * (ev (D.wave v f) (bad i)).re + 512*C^2 * (t^2/u) * mass (D.wave v f)) := by
  rw [← D.price_sum,pair_edge,Finset.mul_sum]
  refine le_trans ?_ (steps_sum i j (D.price_nn v hu t C i f))
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => D.entry_price v hu t h (hF p q (step_mem.mp hq))

end Frame

end IMS
end Hubbard.Electron

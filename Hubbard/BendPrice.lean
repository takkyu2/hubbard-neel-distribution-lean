module

public import Hubbard.NetworkForm

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Charge Electron.Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
variable (Λ : Electron.Lattice M) {i j k : M} {F G : Operator M} {r u : ℝ}

variable {K : Edge M → Bool → ℝ} {v a : M → ℝ} {ψ : Ket M} {p B : ℝ}

theorem cosh_lower (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith only [Real.add_one_le_exp x,Real.add_one_le_exp (-x)]

theorem cosh_cost {x : ℝ} (hx : |x| ≤ 1) : Real.cosh x - 1 ≤ x^2 := by
  rw [Real.cosh_eq]
  linarith only [(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hx),
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_neg] : |-x| ≤ 1))]

def Smooth (s : M → ℝ) := ∀ e : Edge M, |s e.1 - s (tip Λ e)| ≤ 1

def dirichlet (s : M → ℝ) := ∑ e : Edge M, (s e.1 - s (tip Λ e))^2

variable {s : M → ℝ} {Λ}

omit [Fintype M] in
theorem raised_bound (hs : Smooth Λ s) (hr : 0 ≤ r) (e : Edge M) (d : Bool) :
    |raised Λ r s e d| ≤ 2*r := by
  cases d
  · simpa [raised,abs_of_nonneg hr] using show r ≤ 2*r by linarith
  have hh : 0 ≤ Real.cosh (s e.1 - s (tip Λ e)) :=
    zero_le_one.trans (cosh_lower _)
  have hh' : (s e.1 - s (tip Λ e))^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hs _)
  rw [raised,ite_eq_left rfl,abs_of_nonneg (mul_nonneg hr hh),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [cosh_cost (hs e),hh']) hr

theorem bend_value (Λ : Electron.Lattice M) (r : ℝ) (s : M → ℝ) (ψ : Ket M) :
    (ev ψ (bend Λ r s)).re = ∑ e : Edge M,
      (Real.cosh (s e.1 - s (tip Λ e))-1) * (r*(ev ψ (link ω e.1 (tip Λ e) true)).re) := by
  simp only [bend,ev_sum,Complex.re_sum,ev_smul,Complex.re_ofReal_mul,
    Fintype.sum_prod_type,tip,mul_assoc,mul_left_comm r]

theorem bend_price (hΛ : Four Λ) (hr : 0 ≤ r) (hu : 0 < u)
    (hs : Smooth Λ s) (hB : 0 ≤ B)
    (hv : ∀ e : Edge M, s e.1 ≠ s (tip Λ e) → |v e.1| ≤ B)
    (ha : ∀ i, 0 ≤ a i) :
    pressure (network Λ u (raised Λ r s) v a) ≤
      pressure (network Λ u (fun _ _ => r) v a) +
        (B + 1088*(r^2/u))*dirichlet Λ s := by
  have hh := network_peak Λ u (raised Λ r s) v a
  apply hh.compare (network_peak ..)
  intro ψ hn he
  rw [network_raised,add_sub_cancel_left,bend_value,dirichlet,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hz : s e.1 = s (tip Λ e)
  · simp [hz]
  have hb := link_peak hΛ hu (raised_bound hs hr) hh hn he
    (Λ.ne e.1 e.2) (ha e.1) true
  have hi := hb.trans (add_le_add_left (hv e hz) _)
  rw [mul_comm]
  exact mul_le_mul hi (cosh_cost (hs e)) (sub_nonneg.mpr (cosh_lower _)) (by positivity)

def uniformP (Λ : Electron.Lattice M) (r u : ℝ) (v a : M → ℝ) :=
  pressure (network Λ u (fun _ _ => r) v a)

def response (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (x y : ℝ) :=
  uniformP Λ r u v (signal f g x y)

theorem mixed_cell (hΛ : Four Λ) (hr : 0 ≤ r) (hu : 0 < u)
    (hs : Smooth Λ s) (hB : 0 ≤ B)
    (hv : ∀ e : Edge M, s e.1 ≠ s (tip Λ e) → |v e.1| ≤ B)
    {f g : M → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {x : ℝ} (hx : 0 ≤ x) (he : ∀ i, f i ≠ 0 → s i = x) (hd : ∀ i, g i ≠ 0 → s i = -x) :
    |response Λ r u v f g (Real.exp x) (Real.exp x) -
      response Λ r u v f g (Real.exp x) (Real.exp (-x)) -
      response Λ r u v f g (Real.exp (-x)) (Real.exp x) +
      response Λ r u v f g (Real.exp (-x)) (Real.exp (-x))| ≤
    4 * ((B + 1088*(r^2/u))*dirichlet Λ s) := by
  have hb := bend_price hΛ hr hu hs hB hv (a := signal f g 1 1)
    (fun i => by simpa [signal] using add_nonneg (hf i) (hg i))
  have hh := mixed_response Λ r hu.le v hf hg hx he hd
  simp only [pressure_bent,level_eq,add_sub_add_right_eq_sub] at hh
  unfold response uniformP
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2,hb]

end Transverse
end Hubbard

module

public import Hubbard.CurrentScale
public import Hubbard.Moderate

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Electron.Charge

open Real
variable {a b u v x y z : ℝ} {m q : ℕ}

open XY ChargeFlow Exchange Support
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)} {ρ β c R t : ℝ} {n : ℕ}

open Fermion
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ψ : Operator (Site L) →L[ℝ] E} {ω : Ordering (Site L)} {e : ℝ}
    {U V : Operator (Site L)} {i j : Site L}

namespace Deep
variable {p α δ ε : ℝ}

def cutoff (x : ℝ) : ℕ := ⌈8*x⌉₊
def slope (p x : ℝ) := (p*log x)^2



theorem volume (hs : (Y.card:ℝ) ≤ exp z) (hq : 10*(q:ℝ)+1 ≤ exp z) (hz : 3*z ≤ y) :
    ((Halo.grow Y (5*q)).card:ℝ) ≤ exp y := by
  have hh : ((Halo.grow Y (5*q)).card:ℝ) ≤
      (Y.card:ℝ)*(2*(5*(q:ℝ))+1)^2 := by exact_mod_cast Halo.grow_card Y (5*q)
  have hf : 2*(5*(q:ℝ))+1 ≤ exp z := by linarith
  refine hh.trans (le_trans ?_ (exp_le_exp.mpr hz))
  rw [show 3*z = z+(z+z) by ring,exp_add,exp_add,← sq]
  gcongr

theorem make (hx : 100 ≤ x) (hp : 2 ≤ p) (hl : 1000*p^2 ≤ log x)
    (ha : 0 ≤ α) (hz : x^α*(p*log x)^3 ≤ x)
    (hr : (log x)^3 ≤ ρ) (hs : (Y.card:ℝ) ≤ x^p)
    (hc : 0 ≤ c) (he : exp (-(2*x)) ≤ ε) :
    Range Y (cutoff x) (slope p x) ρ (exp (slope p x)*(c+ε)) c := by
  have h₀ : 1 ≤ x := by linarith
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < p := by linarith
  have h₃ : 1000 ≤ p*log x := by
    have h₄ : 1000 ≤ log x := by nlinarith
    exact h₄.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have h₄ : 3 * (p*log x) ≤ slope p x := by unfold slope;nlinarith
  have h₅ : x^p = exp (p * log x) := by rw [rpow_def_of_pos h₁,mul_comm]
  have hq : (cutoff x:ℝ) < 8*x+1 := Nat.ceil_lt_add_one (by positivity)
  have hq' : 8*x ≤ (cutoff x:ℝ) := Nat.le_ceil _
  have hj : 10*(cutoff x:ℝ)+1 ≤ exp (p*log x) := by
    rw [← h₅]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h₀ hp)
    rw [Real.rpow_two]
    nlinarith
  have hy : 4096 ≤ slope p x := by unfold slope;nlinarith
  have hy' : 1 ≤ exp (slope p x) := one_le_exp (by linarith)
  have hε : 0 ≤ ε := (exp_pos _).le.trans he
  refine ⟨hy,?_,?_,?_,volume (hs.trans_eq h₅) hj h₄,?_,hc,?_⟩
  · unfold slope
    rw [mul_pow]
    refine le_trans ?_ hr
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (log x))]
  · have h₆ := one_le_rpow h₀ ha
    have h₇ := (le_mul_of_one_le_left (pow_nonneg (by linarith : 0 ≤ p*log x) 3) h₆).trans hz
    unfold slope
    linarith only [h₇,hq',h₁,mul_le_mul_of_nonneg_right h₃ (sq_nonneg (p*log x))]
  · refine le_trans (b:=exp (p*log x)) (by linarith) (exp_le_exp.mpr (by linarith))
  · exact (exp_le_exp.mpr (by linarith : -(cutoff x:ℝ)/4 ≤ -(2*x))).trans
      (he.trans ((le_add_of_nonneg_left hc).trans (le_mul_of_one_le_left (add_nonneg hc hε) hy')))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε) (exp_pos _).le



theorem word_rate (hx : 1 ≤ x) (ha : 0 ≤ α)
    (hl : 42 ≤ p*log x) (hz : x^α*(p*log x)^3 ≤ δ*x) (hn : (n:ℝ) ≤ x^α) :
    exp (41*(n:ℝ)*slope p x) * exp (slope p x) ≤ exp (δ*x) := by
  have h₁ : 41*(n:ℝ)+1 ≤ x^α*(p*log x) := by
    linarith only [hn,one_le_rpow hx ha,mul_le_mul_of_nonneg_left hl
      (rpow_nonneg (zero_le_one.trans hx) α)]
  rw [← exp_add,exp_le_exp,slope]
  linarith only [hz,mul_le_mul_of_nonneg_right h₁ (sq_nonneg (p*log x))]

theorem eventually_window (hp : 2 ≤ p) (ha : 0 ≤ α) (hu : α < 1) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, ∀ {L : ℕ} {Y : Finset (Site L)} {ρ c ε : ℝ},
    (log x)^3 ≤ ρ → (Y.card:ℝ) ≤ x^p → 0 ≤ c → exp (-(2*x)) ≤ ε →
    Range Y (cutoff x) (slope p x) ρ (exp (slope p x)*(c+ε)) c ∧
      1 ≤ x ∧ (log x)^2 ≤ slope p x ∧
      ∀ n : ℕ, (n:ℝ) ≤ x^α →
        exp (41*(n:ℝ)*slope p x) * exp (slope p x) ≤ exp (δ*x) := by
  filter_upwards [Record.Cube.Rates.power_eventually hp hu hd,
    Record.Cube.Rates.power_eventually hp hu zero_lt_one,eventually_ge_atTop (100:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1000*p^2))] with x hz hy hx hl
  have h₁ : 1 ≤ x := by linarith
  have h₂ : 42 ≤ log x := by nlinarith
  have h₃ : log x ≤ p*log x := le_mul_of_one_le_left (log_nonneg h₁) (by linarith)
  rw [one_mul] at hy
  intro L Y ρ c ε hr hs hc he
  exact ⟨make hx hp hl ha hy hr hs hc he,h₁,pow_le_pow_left₀ (log_nonneg h₁) h₃ _,
    fun n hn => word_rate h₁ ha (h₂.trans h₃) hz hn⟩


end Deep
end Hubbard.Electron.Charge

module

public import Hubbard.DeepSchedule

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



namespace Range
local notation "p₀" => schedule q y ρ
local notation "r₀" => exp (-ρ)
variable (h : Range Y q y ρ β c)
include h



theorem after_bound : LogLe ((p₀).after (3*q)) (2*ρ-5*y) := by
  have hh : LogLe ((↑(3*q:ℕ):ℝ)) (2*y) := by
    push_cast
    exact ((h.const (by norm_num : |(3:ℝ)| ≤ 4096)).times h.depth_bound).mono (by linarith)
  exact h.wait_bound.plus (hh.times (.exact_exp (2*ρ-8*y))) h.two
    (by linarith only [h.fast,h.yp]) (by linarith)

theorem span_bound : LogLe (p₀).span (2*ρ-4*y) :=
  h.before_bound.plus h.after_bound h.two (by linarith only [h.fast,h.yp]) (by linarith)

theorem scaled_span : 8*(p₀).span * r₀^2 ≤ exp (-y) := by
  have ht := ((h.const (by norm_num : |(8:ℝ)| ≤ 4096)).times h.span_bound).times
    ((LogLe.exact_exp (-ρ)).power 2)
  exact (ht.mono (by norm_num;linarith only [h.yp])).out

theorem travel_cost (n : ℕ) : LogLe ((2*(p₀).scale)^n) (41*(n:ℝ)*y) := by
  have hx := ((h.const (by norm_num : |(2:ℝ)| ≤ 4096)).times (.exact_exp (40*y))).power n
  exact hx.mono (by apply le_of_eq; ring)



local notation "H₀" => K he ω r₀ e

theorem current (hk : (H₀).PosSemidef) (hf : ∀ A, ‖Ψ A‖ ≤ ‖A‖)
    (hh : RecordBound ω (Halo.grow Y q) H₀ (p₀).span c Ψ)
    (hw : Current.Walk (squareBox he) (↑Y) i j n)
    (hU : Mask.Product Y U) (hV : Mask.Product Y V) :
    ‖Ψ (surround H₀ ((p₀).before (3*q)) ((p₀).after (3*q))
      (U * Current.twist ω i j * V))‖ ≤ exp (41*(n:ℝ)*y) * β := by
  have hp := (((Circuit.mask hU).spend.mul (travel_current (o:=ω) hw)).mul
    (Circuit.mask hV).spend)
  simp only [Nat.zero_add,Nat.add_zero,one_mul,mul_one] at hp
  let W := Ψ.comp (surround H₀ ((p₀).before (3*q)) ((p₀).after (3*q)))
  have hx := h.feasible he
  have hs := zero_le_one.trans h.scale_bound
  have h₀ := h.bpos.le
  have hc : 0 ≤ (p₀).scale^n * β := by positivity
  have hy := hp.norm_map W.toLinearMap hc (fun k hkn _ hB =>
    (hx.read hk hf hh hB).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h.scale_bound hkn) h₀))
  rw [← mul_assoc,← mul_pow] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right (h.travel_cost n).out h₀)


end Range
end Hubbard.Electron.Charge

module

public import Hubbard.ClusterColor

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding price single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Hubbard.Electron.Record.Branch.Exterior
open Fermion Charge Exchange ChargeFlow Support Signal Set
variable {I : Type} [Fintype I]
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)}
    {r e T J v t u s R δ c : ℝ} {n d k m q N : ℕ}
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "K₀" => K he ω r e
local notation "𝒪" => Operator (Site L)
variable {D : Exterior (squareBox he) (K he (spinOrder (Site L)) r e) Ω I}
    {W : Operator (Site L) →L[ℝ] ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] ℝ}
    {i j : Site L} {A B : Operator (Site L)}

variable {τ : Timing} {β : ℝ}

open Real Charge.Deep
variable {P α ρ y ξ ε η : ℝ}
local notation "time₀" => schedule (cutoff ξ) (Deep.slope P ξ) ρ
local notation "r₀" => exp (-ρ)

def count (m k u : ℕ) : ℕ := m*(2*(u+u)+1)^2*k+1

theorem count_le (hp : 2 ≤ P) (hx : 512 ≤ ξ) (hl : 8 ≤ log ξ)
    (hm : (m:ℝ) ≤ ξ^P) (hk : (k:ℝ) ≤ ξ^P) :
    (count m k (padding time₀):ℝ) ≤ exp (slope P ξ - (log ξ)^2) := by
  have hx₀ : 0 < ξ := by linarith
  have hh : (cutoff ξ:ℝ) < 8*ξ+1 := Nat.ceil_lt_add_one (by positivity)
  have ht : (↑(2*(padding time₀ + padding time₀)+1 : ℕ):ℝ) ≤ ξ^P := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ ξ) hp)
    rw [Real.rpow_two]
    change (↑(2*((6*cutoff ξ+2*cutoff ξ+2)+(6*cutoff ξ+2*cutoff ξ+2))+1 : ℕ):ℝ) ≤ _
    push_cast
    nlinarith
  have hp₀ : 1 ≤ ξ^P := one_le_rpow (by linarith) (by linarith)
  have hb : 1 ≤ ξ^P * (ξ^P)^2 * ξ^P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp₀ (one_le_pow₀ hp₀)) hp₀
  rw [count,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  refine le_trans (add_le_add (b:=ξ^P * (ξ^P)^2 * ξ^P) (by gcongr) hb) ?_
  rw [← two_mul,rpow_def_of_pos hx₀,mul_comm (log ξ)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (by positivity)) ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,exp_le_exp,Deep.slope]
  have h₀ : 2*log ξ ≤ P*log ξ := by gcongr
  have h₁ : 16 ≤ P*log ξ := by linarith
  nlinarith [pow_le_pow_left₀ (by linarith) h₀ 2]

theorem total_span (hp : 2 ≤ P) (hx : 512 ≤ ξ) (hl : 8 ≤ log ξ)
    (hm : (m:ℝ) ≤ ξ^P) (hk : (k:ℝ) ≤ ξ^P)
    (h : Range Y (cutoff ξ) (Deep.slope P ξ) ρ β c) :
    (count m k (padding time₀):ℝ) * (2*(time₀).span) ≤ exp (-(log ξ)^2) / r₀^2 := by
  rw [le_div_iff₀ (by positivity),mul_assoc]
  have hn := count_le (ρ:=ρ) hp hx hl hm hk
  have he : 2*(time₀).span*r₀^2 ≤ exp (-(Deep.slope P ξ)) := by
    have he' := h.scaled_span
    nlinarith only [he',exp_pos (-(Deep.slope P ξ))]
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ count m k (padding time₀))).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Hubbard.Electron.Record.Branch.Exterior

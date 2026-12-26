module

public import Hubbard.ClusterSpan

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

theorem costs (he : Even (L+3)) (h : Range Y (cutoff ξ) (Deep.slope P ξ) ρ β c)
    (hd : exp (41*(d:ℝ)*Deep.slope P ξ) * exp (Deep.slope P ξ) ≤ exp (δ*ξ))
    (hx : 0 ≤ δ*ξ) (ht : 0 < t) (hu : t ≤ exp (-(2*δ*ξ))) :
    Bounds time₀ d t (exp (δ*ξ)) (exp (2*δ*ξ)) (exp (Deep.slope P ξ)) := by
  have hz : 0 ≤ Deep.slope P ξ := sq_nonneg _
  have hi := h.feasible he
  have ht₀ := hi.memory.time
  have h₁ := h.travel_cost d
  have hv := (mul_le_mul_of_nonneg_right h₁.out (exp_pos _).le).trans hd
  have hw : (2:ℝ)^d ≤ exp (δ*ξ) := by
    refine le_trans ?_ hv
    have hs := h.scale_bound
    have hb : (2:ℝ) ≤ 2*(time₀).scale := le_mul_of_one_le_right (by norm_num) hs
    exact (pow_le_pow_left₀ (by norm_num) hb d).trans
      (le_mul_of_one_le_right (by have := zero_le_one.trans hs;positivity) (one_le_exp hz))
  have he : exp (2*δ*ξ) = exp (δ*ξ)*exp (δ*ξ) := by rw [← Real.exp_add];congr 1;ring
  refine ⟨ht₀.trans (hi.wait_le _),ht₀.trans (hi.after_le _),ht,one_le_exp (by linarith),
    ?_,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  · rw [he];exact mul_le_mul_of_nonneg_left hw (exp_pos _).le
  rw [he];exact mul_le_mul_of_nonneg_left hv (exp_pos _).le

theorem per_term (hx : 2 ≤ δ*ξ) (t : ℝ) :
    3*(t*exp (2*δ*ξ))^2 ≤ t^2 * exp (5*δ*ξ) := by
  rw [mul_pow,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  have hh : 3 ≤ exp (δ*ξ) := by linarith [Real.add_one_le_exp (δ*ξ)]
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

/-- Deep strong coupling, allowing arbitrary label multiplicity bounded
polynomially in the logarithmic scale. No external comparison estimate enters. -/
theorem deep_family (hp : 2 ≤ P) (ha : 0 ≤ α) (hu : α < 1) (hd : 0 < δ) :
    ∀ᶠ ξ : ℝ in atTop, ∀ {L : ℕ} {he : Even (L+3)} {ι : Type} [Fintype ι]
      {Y : ι → Finset (Site L)} {Q : ι → Operator (Site L)} {ρ t : ℝ} {m k d : ℕ}
      {ψ φ : Ket (Site L)},
    (log ξ)^3 ≤ ρ → exp (-(2*ξ)) ≤ t → t ≤ exp (-(2*δ*ξ)) →
    (m:ℝ) ≤ ξ^P → (k:ℝ) ≤ ξ^P → (d:ℝ) ≤ ξ^α →
    (∀ i, (Y i).card ≤ m) → (∀ x, (Cube.labels Y x).card ≤ k) →
    (∀ i, ShortSum (squareBox he) (Y i) d (Q i) (exp (δ*ξ))) →
    (∀ i, IsSelfAdjoint (Q i)) →
    Ground (squareBox he) (spinOrder (Site L)) (exp (-ρ)) 1 ψ →
    Half (spinOrder (Site L)) φ → mass φ = 1 →
    t * |(ev φ (∑ i, Q i)).re| ≤ Fintype.card ι * (t^2 * exp (5*δ*ξ)) +
      exp (-(log ξ)^2) / exp (-ρ)^2 *
        (energy (squareBox he) (spinOrder (Site L)) (exp (-ρ)) 1 φ -
          energy (squareBox he) (spinOrder (Site L)) (exp (-ρ)) 1 ψ) := by
  filter_upwards [Deep.eventually_window hp ha hu hd,eventually_ge_atTop (512:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 8),eventually_ge_atTop (2/δ)] with
    ξ hx h₀ hl hδ
  intro L he ι _ Y Q ρ t m k d ψ φ hr ht ht' hm hk hnd hY hb hQ hs hg hv hn
  have hy : 2 ≤ δ*ξ := by rw [mul_comm];exact (div_le_iff₀ hd).mp hδ
  have ht₀ := (exp_pos _).trans_le ht
  obtain ⟨h,_,_,hw⟩ := hx (Y:=(∅ : Finset (Site L))) hr
    (by simp;exact rpow_nonneg (by linarith) _) le_rfl ht
  have hz := costs he h (hw d hnd) (by linarith) ht₀ ht'
  have hf (i) (c : ℝ) (hc : 0 ≤ c) := (hx (Y:=Y i) hr
    ((Nat.cast_le.mpr (hY i)).trans hm) hc ht).1.feasible he
  refine (hz.measure hg hf hY hb (Nat.lt_succ_self _) hQ hs hv hn).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (per_term hy t) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (total_span hp h₀ hl hm hk h) (sub_nonneg.mpr (hg.2.2 φ hn hv)))

end Hubbard.Electron.Record.Branch.Exterior

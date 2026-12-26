module

public import Hubbard.BalancedField
public import Hubbard.FixedTail

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ} {S : Finset (Site L)}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B : ℕ} {F : Finset ι} {x : ι → Site L}
  {I : ι → Finset κ} {y : ι → κ → Site L} {s : ι → κ → ℕ}
  {n τ : ℝ}

def margin (B : ℕ) := 1/(1+|reserve B 1|)

def cutoff := 480000000*(principal 1 + 1)

theorem margin_pos (B : ℕ) : 0 < margin B := by unfold margin;positivity

theorem cutoff_pos : 0 < cutoff := by
  have hh := principal_pos (show (0:ℝ) ≤ 1 by norm_num)
  unfold cutoff
  positivity

theorem loss_bound {r : ℝ} (hT : 4 ≤ T) (hr : 0 ≤ r) (h : r ≤ margin B) :
    loss T B r ≤ (principal 1 + 1) * (Real.log T)^2 := by
  have hz : reserve B 1 * r ≤ 1 := by
    rw [margin,le_div_iff₀ (by positivity),mul_comm] at h
    exact (mul_le_mul_of_nonneg_right
      ((le_abs_self (reserve B 1)).trans (by linarith)) hr).trans h
  unfold loss
  linarith only [hz,one_le_pow₀ (log_lower hT) (n:=2)]

theorem small_loss {r : ℝ} (hT : 4 ≤ T) (hr : 0 ≤ r) (h : r ≤ margin B)
    (hbig : cutoff * F.card * (Real.log T)^2 ≤ n*τ^2) :
    F.card * loss T B r + 30000000*(τ/120000000)^2*n ≤ (τ/120000000)*(n*τ/2) := by
  unfold cutoff at hbig
  linarith only [hbig,mul_le_mul_of_nonneg_left (loss_bound hT hr h)
    (Nat.cast_nonneg (α:=ℝ) F.card)]

theorem balanced_tail_aux {μ : Measure (Space Y)} [IsProbabilityMeasure μ]
    (ht : 0 < τ) (hd : 0 < d)
    (hh : (∫ r, sample g a r ∂Bias.law μ (action (τ/120000000) d g a)) ≤ n*τ/2) :
    μ.real {r | n*τ ≤ sample g a r} ≤ Real.exp (-(n*d*τ^2/240000000)) := by
  let c := τ/120000000
  have hc : 0 < c := by unfold c; positivity
  have hs := action_cont c d g a
  have hm : Bias.moment μ (action c d g a) ≤ Real.exp (c*d*(n*τ/2)) := by
    apply Seed.moment_le hs
    unfold action
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have he : -(n*d*τ^2/240000000) = c*d*(n*τ/2)-c*d*(n*τ) := by unfold c;ring
  rw [he]
  exact Bias.event_tail hs (measurableSet_le measurable_const (sample_cont g a).measurable)
    (fun _ hr => mul_le_mul_of_nonneg_left hr (by positivity)) hm

/-- Directional concentration on disjoint balanced subtiles, in the regime of MS (18.5).
No comparison theorem or ancillary spectral measurement is assumed. -/
theorem Balanced.tail (h : Balanced F T x I y s g n d)
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ha : Direction a) (hT : 4 ≤ T) (hb : T ≤ B) (hL : 12*B ≤ L+3)
    (ht : 0 < t) (hu : 0 < u) (hr : t/u ≤ margin B)
    (hg : Ground (squareBox he) ω t u ψ)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hbig : cutoff * F.card * (Real.log T)^2 ≤ n*τ^2) :
    (outcomes (squareBox he) ω ψ p).real {r | n*τ ≤ sample g a r} ≤
      Real.exp (-(n*d*τ^2/240000000)) := by
  let := prob_outcomes (squareBox he) ω ψ hp hg.1
  have hc : 0 < τ/120000000 := by positivity
  have hh := h.tilt hp hm ha hT hb hL hc (by linarith) ht hu hg
  apply balanced_tail_aux hτ (zero_lt_one.trans_le h.side)
  exact le_of_mul_le_mul_left
    (hh.trans (small_loss hT (div_pos ht hu).le hr hbig)) hc

end Signal
end Hubbard

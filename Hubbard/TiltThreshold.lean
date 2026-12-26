module

public import Hubbard.ScaleTails

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ ν : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ} {U : Set Ω}

def tilt (x : ℝ) (f g : Ω → ℝ) (ω : Ω) :=
  powR x (8003/10000)*f ω - powR x (81/100)*g ω

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem tilt_cont (x : ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (tilt x f g) := by
  unfold tilt
  fun_prop

theorem tilt_cap (k x : ℝ) :
    powR x (8003/10000)*(k*powR x (1/10000)) = tiltCap x k := by
  rw [tiltCap,mul_left_comm,← powR_add]
  norm_num

theorem tilt_penalty (hx : Huge x) (hk : 0 ≤ k) :
    tiltCap x k / powR x (81/100) ≤ k * powR x (-9/1000) := by
  rw [div_le_iff₀ (pos _ _),mul_assoc,← powR_add]
  exact mul_le_mul_of_nonneg_left (powR_mono hx.nn (by norm_num)) hk

theorem tilt_gain (hx : Huge x) (hk : 0 ≤ k) (hd : k*powR x (-1/10000) ≤ d) :
    k * powR x (8001/10000) ≤ powR x (8003/10000)*d/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (pos _ _).le)
  rw [mul_left_comm (powR x (8003/10000)),← powR_add,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hk
  rw [show (8003/10000:ℝ)+(-1/10000) = 8001/10000 + 1/10000 by norm_num,powR_add]
  exact mul_le_mul_of_nonneg_left ((by norm_num : (2:ℝ) ≤ 10^20).trans hx.slack) (pos _ _).le

theorem tilted_exclusion (hx : Huge x) (hk : 0 ≤ k)
    (hd : k * powR x (-1/10000) ≤ d) (hf : Continuous f) (hg : Continuous g)
    (hv : ∀ r, f r ≤ k * powR x (1/10000)) (hn : ∀ r, 0 ≤ g r)
    (hm : MeasurableSet U) (hz : ∀ r ∈ U, g r = 0) (hu : ∀ r ∈ U, d ≤ f r)
    (hc : let ν := Bias.law μ (tilt x f g)
          Bias.Dominated μ ν (tiltCap x k) → Bulk x k (∫ r, g r ∂ν) (-9/1000) →
          (∫ r, f r ∂ν) < d/2) :
    μ.real U ≤ exp (-(k * powR x (8001/10000))) := by
  have ht := pos x (8003/10000)
  have hb := tilt_gain hx hk hd
  have hn' := (mul_nonneg hk (pos x (8001/10000)).le).trans hb
  refine (Bias.forbidden ht (pos x (81/100)) hn' (tilt_cont x hf hg) hf hg
    (fun _ => rfl) hv hn hm hz hu ?_).trans (exp_le_exp.mpr ?_)
  · intro ν hm' hp
    rw [tilt_cap] at hm' hp
    rw [show powR x (8003/10000)*d/2 / powR x (8003/10000) = d/2 by field_simp]
    exact hc hm' (hp.trans (tilt_penalty hx hk))
  linarith only [hb]

end Hubbard.Cascade

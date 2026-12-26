module

public import Hubbard.MeshTest

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}
variable {o z : Site L} {p : Plane} {he : Even (L+3)} {s t : Signal.Index}
  {w : Space (Site L)}

theorem drift_small (hc : 0 < c) (r : ℕ) :
    ∀ᶠ j : ℕ in atTop, (model j).drift c (exp (-(j:ℝ))) ≤ 1 / (j:ℝ)^r := by
  have h := ((decay_power (65+r)).mul_const (4*(8/c+8/c))).add
    ((decay_power r).mul_const (8/c))
  simp only [zero_mul,add_zero] at h
  filter_upwards [eventually_ge_atTop 2,h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with j hj he
  have hv : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  apply (le_div_iff₀ (by positivity : 0 < (j:ℝ)^r)).mpr
  have hh := mul_le_mul_of_nonneg_right (half_upper hj) (show 0 ≤ (8/c)*(j:ℝ)^r by positivity)
  simp only [Mesh.drift,model,Nat.cast_pow]
  simp only [pow_add] at he
  linarith only [he,hh]

structure UniformMesh (c σ : ℝ) (n r : ℕ) : Prop where
  high : Large n
  decay : 0 < σ
  ready : 4 ≤ σ*n
  cert : ∀ j ≥ n, Certified c σ j
  drift : ∀ j ≥ n, (model j).drift c (exp (-(j:ℝ))) ≤ 1/(j:ℝ)^r

theorem uniform_mesh (hc : 0 < c) (hc' : c ≤ 1) (r : ℕ) :
    ∃ σ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop, UniformMesh c σ n r := by
  obtain ⟨σ,hσ,h⟩ := calibrate_all hc hc'
  refine ⟨σ,hσ,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (drift_small hc r))
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2^200),
    (ht.const_mul_atTop hσ).eventually (eventually_ge_atTop 4)] with n hn h₀ h₁
  exact ⟨h₀,hσ,h₁,fun j hj => (hN j (hn.trans hj)).1,fun j hj => (hN j (hn.trans hj)).2⟩

end Hubbard.Weave

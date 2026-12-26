module

public import Hubbard.Rotations
public import Hubbard.Weak
public import XXZ.CornerRule
public import XXZ.Sphere

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

theorem spin_stable : SpinStable := by
  intro ω h a b hab
  have he (η : State) (x y : Cell) :
      (corr η x y).re + zz η x y = (Neel.exchange η x y + 1)/4 := by
    unfold Neel.exchange zz
    ring
  have hb (e : Bool) : Neel.exchange (spin a b ω) 0 (step e) =
      Neel.exchange ω 0 (step e) := Neel.exchange_spin hab h.1.1 (step_ne _)
  refine ⟨h.1.spin hab,fun η hη => ?_⟩
  have hu := h.2 _ hη
  simpa only [heisEnergy,he,hb] using hu

theorem symmetric_exists : ∃ ω, SymMin ω :=
  sym_min_exists_of_stable spin_stable

theorem sum_rule : SumRule := by
  intro ω hm
  have h : Square.Minimizes (1/2) (2*(1/2)) (2*(2*(1/2))) ω := by norm_num; exact hm
  have he := Corner.law (by norm_num : (0:ℝ) < 1/2) h
  norm_num at he
  rw [he,R]
  ring

theorem weights_singleton : weights = {R^2/3} :=
  weights_singleton_of sum_rule symmetric_exists

theorem gamma_eq : gammaLower = R^2/3 ∧ gammaUpper = R^2/3 := by
  simp [gammaLower,gammaUpper,weights_singleton]

theorem gamma_each {ω : State} {μ : Measure Brillouin} (hm : HeisMin ω)
    (hi : Isotropic ω) (hs : Spectrum (xx ω 0) μ) :
    μ.real Set.univ = 1/4 ∧ μ.real {Q} = R^2/3 := by
  have he := (spin_spectrum hm.1 hi).2 μ hs
  exact ⟨he.1,he.2.trans (radius_identity sum_rule hm hi)⟩

theorem from_comparison {q : ℕ → ℝ} (hb : ∀ᶠ n in atTop, q n ∈ Set.Icc (0:ℝ) 1)
    (h : Comparison weights q) : Tendsto q atTop (𝓝 (R^2)) :=
  squeeze_comparison weights_singleton hb h

open Rotations

theorem sphere_family : ∃ F, SphereFamily F := by
  have hs := Neel.main (1/2) (by norm_num)
  rw [show 2*((1:ℝ)/2) = 1 by norm_num, show 4*((1:ℝ)/2) = 2 by norm_num] at hs
  obtain ⟨η,F,_,_,hc,_,hv,hx,hw,hu⟩ := hs
  have he (ω) : CellOrder.Pure (1/2) 1 2 1 ω ↔ ω ∈ Set.range F :=
    Neel.at_even.symm.trans (hx 1 (by decide) ω)
  have hp (d) := (he _).mpr (Set.mem_range_self d)
  refine ⟨F,build_family hc (fun d => (hp d).min.1.1)
    (fun d => ((hv d).2 0).1) (fun d x => ((hv d).2 x).2) ?_ ?_ ?_ ?_⟩
  · exact fun ω h => ((hw 1 _).mp (CellOrder.periodic_of_min h 1)).2
  · intro hR
    exact hu (by unfold R at hR; linarith)
  · intro t d
    apply (he _).mp
    have hb : CellOrder.Pure (1/2) (2*(1/2)) (2*(2*(1/2))) 1 (F d) := by
      norm_num
      exact hp d
    have ht := Neel.pure_turn (by decide : Even (1+3))
      (Real.cos_sq_add_sin_sq (t/2)) hb
    norm_num at ht
    exact ht
  · exact fun d => (he _).mp (Neel.pure_phase Complex.norm_I (hp d))

theorem heisenberg_moments {ω : State} (hm : HeisMin ω) (hi : Isotropic ω) (k : ℕ) :
    Tendsto (fun n => ZWindow.moment ω (Square.square n) k) atTop (𝓝 (unifMoment R k)) :=
  heis_window sum_rule sphere_family.choose_spec hm hi k

theorem heisenberg_law {ω : State} (hm : HeisMin ω) (hi : Isotropic ω) (hr : 0 < R) :
    Tendsto (fun n => (ZWindow.law hm.1.1 (Square.square n)).measure
      (ZWindow.V (Square.square n))) atTop (𝓝 (Weak.uniform R hr)) :=
  Weak.distribution hr radius_bound (fun _ σ => ZWindow.V_abs σ) (heisenberg_moments hm hi)

end Hubbard

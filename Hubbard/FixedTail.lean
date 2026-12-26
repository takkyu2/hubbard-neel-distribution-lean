module

public import Hubbard.MarkCost

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Seed
variable {L N : ℕ} {he : Even (L+3)} {he' : Even (N+3)} {hN : N+3 ≤ L+3}
    {p : ProbabilityMeasure Axis} {F : Finset Cell}
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ι : Type} {G : Finset ι} {z : ι → Site L} {a b v t u δ : ℝ} {φ : Ket (Site L)}

section
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  {μ : Measure T} [IsProbabilityMeasure μ] {s f : T → ℝ} {w V : ℝ}

theorem moment_le (cs : Continuous s) (h : (∫ r, s r ∂Bias.law μ s) ≤ a) :
    Bias.moment μ s ≤ Real.exp a := by
  have hp := Bias.positive μ cs
  rw [← Real.log_le_iff_le_exp hp]
  exact (Bias.score_lower cs (Real.exp_log hp).le).trans h

theorem lower_tail (cf : Continuous f) (ha : 0 < a)
    (h : w*V ≤ ∫ r, f r ∂Bias.law μ (fun r => -a * f r)) :
    μ.real {r | f r ≤ v*V} ≤ Real.exp (-(a*(w-v))*V) := by
  have cs : Continuous (fun r => -a*f r) := continuous_const.mul cf
  have hh : Bias.moment μ (fun r => -a*f r) ≤ Real.exp (-a*(w*V)) := by
    apply moment_le cs
    rw [integral_const_mul]
    exact mul_le_mul_of_nonpos_left h (by linarith)
  rw [show -(a*(w-v))*V = -a*(w*V) - -a*(v*V) by ring]
  exact Bias.event_tail cs (measurableSet_le cf.measurable measurable_const)
    (fun r hr => mul_le_mul_of_nonpos_left hr (by linarith)) hh
end

/-- The constants in the lower-tail exponent and in the window size precede
the choice of the coupling cutoff. The placement is arbitrary. -/
theorem fixed_tail (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (hF : F.Nonempty) (hv : v < R^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, Even (N+3) →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {L : ℕ} (he : Even (L+3)) (hN : N+3 ≤ L+3)
        {t u : ℝ}, 0 < t → 0 < u → t/u ≤ r₀ →
        ∀ {ι : Type} {G : Finset ι} {z : ι → Site L},
          (G : Set ι).PairwiseDisjoint (fun j => garden (z j) N) →
          ∀ {φ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u φ →
            (outcomes (squareBox he) (spinOrder _) φ p).real
              {r | countRead F G z hN r ≤ v*(G.card*XY.volume N)} ≤
            Real.exp (-c*(G.card*XY.volume N)) := by
  obtain ⟨w,hvw,hw⟩ := exists_between hv
  obtain ⟨d,hwd,hd⟩ := exists_between hw
  obtain ⟨δ,hδ,h⟩ := fixed_seed hF hd
  obtain ⟨a,ha,hb,hc⟩ := choose_tilt hδ hwd
  refine ⟨a*(w-v),mul_pos ha (sub_pos.mpr hvw),?_⟩
  filter_upwards [h] with N hN
  intro he'
  obtain ⟨r₀,h₀,hf⟩ := hN he'
  refine ⟨r₀,h₀,?_⟩
  intro L he hL t u ht hu hr ι G z hz φ hg
  let := prob_outcomes (squareBox he) (spinOrder _) φ hp hg.1
  have hs := tilt_lower he he' hp hm ht hu hg hF hL hz hδ ha hb hc
    (fun ψ hn hs => hf he hL ht hu hr hz hg hn hs)
  exact lower_tail (countRead_rep he he' hp hm hF G z hL).1 ha hs

end Seed
end Hubbard

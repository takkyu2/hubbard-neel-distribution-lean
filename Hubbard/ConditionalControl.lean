module

public import Hubbard.AggregateUnion

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}
open Weave
open LocalTurn.Tile hiding grid
open XY hiding single energy term Near grid
variable {L s D n k j l K H : ℕ} {o y₀ z₀ i : Site L} {C : ℝ} {R R' : Space (Site L)}
open Signal
variable {F : Site L → E} {t₀ : Signal.Index}

variable {B J₀ : Finset (Site L)} {ρ ζ α β ξ : ℝ}

variable {F₀ : Finset Plane} {D₀ : ℕ}

open Flux

variable {T U V : Rule} {he : Even (L+3)}

variable {W : Rule} {z₁ : Site L}

variable {S : ℕ → Rule} {φ : ℕ → ℝ} {j₀ j₁ j₂ : ℕ}

variable {M₀ : Mesh} {X : Type} {W₀ : Finset X} {g₀ : X → Site L}
  {P₀ : Site L → Prop} {d₀ : ℕ}

variable {A : Stage} {B₁ : Allowance} {Z G : Finset (Site L)} {v₁ : Plane}

variable {sh : ℕ × Signal.Index} {M₁ M₂ M₃ : Finset (ℕ × Signal.Index)}

open Cascade
variable [Fintype ι] {O : ι → Site L} {i₀ : ι} {u₀ : ι × Label}

variable {d₁ : Deck A B₁ O q} {z₂ : Issue A ι}

open MeasureTheory
variable {μ ν : Measure (Space (Site L))}

open Counts
variable {κ : Type} {W₁ : Finset κ} {a₁ : κ → Site L} {ev : κ → Set (Space (Site L))}


/-- Condition on a hypothetical violation. Only this event needs to be
measurable; no choice of a representative chart is integrated. -/
theorem conditioned {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
    [IsProbabilityMeasure m] {V : Set Ω} (hm : MeasurableSet V)
    (hv : exp (-x) < m.real V) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Bias.Dominated m μ x ∧ ∀ᵐ r ∂μ, r ∈ V := by
  have hp := (exp_pos _).trans hv
  have hn : m V ≠ 0 := by
    intro he
    simp [Measure.real,he] at hp
  refine ⟨ProbabilityTheory.cond m V,⟨?_⟩,?_,?_⟩
  · rw [ProbabilityTheory.cond_apply hm,Set.inter_univ,ENNReal.inv_mul_cancel hn (by finiteness)]
  · intro U _
    rw [Measure.real,ProbabilityTheory.cond_apply hm,ENNReal.toReal_mul,ENNReal.toReal_inv]
    have hx : (m.real V)⁻¹ ≤ exp x := by
      rw [exp_neg] at hv
      exact inv_le_comm₀ hp (exp_pos _) |>.mpr hv.le
    exact mul_le_mul hx (measureReal_mono Set.inter_subset_right) ENNReal.toReal_nonneg
      (exp_pos _).le
  rw [ae_iff,ProbabilityTheory.cond_apply hm]
  have he : V ∩ {r | ¬r ∈ V} = ∅ := by ext;simp
  rw [he,measure_empty,mul_zero]

theorem violation_estimate {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
    [IsProbabilityMeasure m] {T U : Set Ω} {g : Ω → ℝ}
    (ht : MeasurableSet T) (hu : MeasurableSet U) (hp : 0 < b)
    (hl : ∀ r ∈ T, r ∉ U → b ≤ g r) (hn : ∀ r, 0 ≤ g r)
    (hc : ∀ ν : Measure Ω, IsProbabilityMeasure ν → Bias.Dominated m ν x →
      ν.real U ≤ 1/4 ∧ Integrable g ν ∧ (∫ r, g r ∂ν) ≤ b/2) :
    m.real T ≤ exp (-x) := by
  by_contra! h
  obtain ⟨ν,hν,hd,he⟩ := conditioned ht h
  obtain ⟨h₁,h₂,h₃⟩ := hc ν hν hd
  have hi : Integrable (U.indicator (fun _ => b)) ν := (integrable_const b).indicator hu
  have h₄ : (fun _ => b) ≤ᵐ[ν] U.indicator (fun _ => b) + g := by
    filter_upwards [he] with r hr
    rw [Pi.add_apply]
    by_cases hz : r ∈ U
    · rw [Set.indicator_of_mem hz]
      exact le_add_of_nonneg_right (hn r)
    rw [Set.indicator_of_notMem hz,zero_add]
    exact hl r hr hz
  have h₅ := integral_mono_ae (integrable_const b) (hi.add h₂) h₄
  simp only [Pi.add_apply] at h₅
  rw [integral_const,probReal_univ,one_smul,integral_add hi h₂,integral_indicator_const b hu,
    smul_eq_mul] at h₅
  linarith only [hp,h₅,h₃,mul_le_mul_of_nonneg_right h₁ hp.le]

end Hubbard.Compass

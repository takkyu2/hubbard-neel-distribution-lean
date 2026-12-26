module

public import Hubbard.Aligned

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)

open Canonical

variable {u₀ α δ : ℝ}

/-- Current estimate for the product-measurement symbols, allowing any
probability mixture of directions and labels. The coupling condition here is
the moderate part of the two-regime estimate. -/
theorem moderate (hp : Mixed.Uniform p) (hu₀ : 2 ≤ u₀) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Cube.Rates.Window l M b A (t/u) h x u₀ α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        (F : Ω → Space (Site L) → ℂ),
      (∀ᵐ y ∂μ, Tests he m l M b A x (F y)) →
      Integrable (fun y => quantize (squareBox he) (spinOrder _) p (F y)) μ →
      ∀ {ρ : Operator (Site L)}, MatrixState (spinOrder _) ρ →
        h * |value ρ (∫ y, quantize (squareBox he) (spinOrder _) p (F y) ∂μ)| ≤
          (m*h^2*Real.exp (71*δ*x))*ρ.trace.re +
          x^(-(1:ℝ)/3)/u * (value ρ (H (squareBox he) (spinOrder _) t u)
            - energy (squareBox he) (spinOrder _) t u ψ * ρ.trace.re) := by
  filter_upwards [averaged_form 0 hu₀ ha hd hd'] with x hx
  intro L l M b m A t u h he hu w ψ hg Ω _ μ _ F hf hi
  exact hx he hu w hg _ (Canonical.average hi (hf.mono fun _ h' => h'.mem hp))

def quantL (p : ProbabilityMeasure Axis) : C(Space X,ℂ) →ₗ[ℂ] Operator X where
  toFun := fun f => quantize G o p f
  map_add' f g := quant_add G o p f.continuous g.continuous
  map_smul' c f := quant_scale G o p f c

def quantCL (p : ProbabilityMeasure Axis) : C(Space X,ℂ) →L[ℂ] Operator X :=
  (quantL G o p).mkContinuous (∫ r, ‖sheet G o r‖ ∂base X p) (by
    intro f
    change ‖∫ r, f r • sheet G o r ∂base X p‖ ≤ _
    rw [← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (int_symbol G o p f.continuous).norm
      (((sheet_cont G o).norm.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _) ?_)
    intro r
    dsimp only
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm r) (norm_nonneg _))

theorem quant_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : ProbabilityMeasure Axis) {F : Ω → C(Space X,ℂ)} (h : Integrable F μ) :
    (∫ y, quantize G o p (F y) ∂μ) =
      quantize G o p (fun r => ∫ y, F y r ∂μ) := by
  refine ((quantCL G o p).integral_comp_comm h).trans ?_
  change quantize G o p (show C(Space X,ℂ) from ∫ y, F y ∂μ) = _
  congr 1
  funext r
  exact ContinuousMap.integral_apply h r

variable {L H M b m : ℕ} {A x : ℝ} {he : Even (L+3)}

def Averaged (he : Even (L+3)) (m H M b : ℕ) (A x : ℝ) (f : Space (Site L) → ℂ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (F : Ω → C(Space (Site L),ℂ)), Integrable F μ ∧
    (∀ᵐ y ∂μ, Tests he m H M b A x (F y)) ∧
    f = fun r => ∫ y, F y r ∂μ

variable {f : Space (Site L) → ℂ}

theorem Averaged.mem (h : Averaged he m H M b A x f) (hp : Mixed.Uniform p) :
    quantize (squareBox he) (spinOrder _) p f ∈
      closedConvexHull ℝ (Canonical.portfolio he 0 H M b m A x) := by
  obtain ⟨Ω,_,μ,_,F,hi,ht,rfl⟩ := h
  rw [← quant_integral _ _ _ hi]
  apply Canonical.average
  · exact (quantCL (squareBox he) (spinOrder _) p).integrable_comp hi
  exact ht.mono fun _ hv => hv.mem hp

theorem Averaged.cont (h : Averaged he m H M b A x f) : Continuous f := by
  obtain ⟨Ω,_,μ,_,F,hi,_,rfl⟩ := h
  exact (show C(Space (Site L),ℂ) from ∫ y, F y ∂μ).continuous.congr (ContinuousMap.integral_apply hi)

theorem Tests.averaged (h : Tests he m H M b A x f) : Averaged he m H M b A x f := by
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,fun _ => ⟨f,h.cont⟩,
    integrable_const _,ae_of_all _ (fun _ => h),?_⟩
  funext r
  simp

/-- Product-measurement form of the moderate-regime estimate. -/
theorem estimate (hp : Mixed.Uniform p) (hu₀ : 2 ≤ u₀) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Cube.Rates.Window l M b A (t/u) h x u₀ α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ {f}, Averaged he m l M b A x f →
      ∀ {ρ : Operator (Site L)}, MatrixState (spinOrder _) ρ →
        h * |value ρ (quantize (squareBox he) (spinOrder _) p f)| ≤
          (m*h^2*Real.exp (71*δ*x))*ρ.trace.re +
          x^(-(1:ℝ)/3)/u * (value ρ (Electron.H (squareBox he) (spinOrder _) t u)
            - energy (squareBox he) (spinOrder _) t u ψ * ρ.trace.re) := by
  filter_upwards [averaged_form 0 hu₀ ha hd hd'] with x hx
  intro L l M b m A t u h he hu w ψ hg f hf
  exact hx he hu w hg _ (hf.mem hp)

end Readout
end Hubbard.Electron

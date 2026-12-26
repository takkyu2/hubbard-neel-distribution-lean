module

public import Hubbard.Axes

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace

namespace Canonical
variable {o : Ordering X} {ρ Q B : Operator X} {v : Ket X}


variable {D : Operator X} {h a τ : ℝ}
open MeasureTheory Record
variable {p α δ : ℝ}

def linear (ρ : Operator X) : Operator X →ₗ[ℝ] ℝ where
  toFun := value ρ
  map_add' Q B := by simp [value,mul_add]
  map_smul' r Q := by simp [value,Matrix.trace_smul]



theorem through_hull {F : Set (Operator X)} {c : ℝ}
    (hh : 0 ≤ h) (ht : ∀ Q ∈ F, h*|value ρ Q| ≤ c)
    (hq : Q ∈ closedConvexHull ℝ F) :
    h * |value ρ Q| ≤ c := by
  let f := h • linear ρ
  have he (Y : Operator X) : f Y ∈ Set.Icc (-c) c ↔ h * |value ρ Y| ≤ c := by
    change -c ≤ h*value ρ Y ∧ h*value ρ Y ≤ c ↔ _
    rw [← abs_le,abs_mul,abs_of_nonneg hh]
  have hi : F ⊆ f ⁻¹' Set.Icc (-c) c := fun Y hy => (he Y).mpr (ht Y hy)
  exact (he Q).mp (closedConvexHull_min hi ((convex_Icc ..).linear_preimage f)
    (isClosed_Icc.preimage f.continuous_of_finiteDimensional) hq)

theorem average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → Operator X} {F : Set (Operator X)} (hi : Integrable f μ)
    (hf : ∀ᵐ x ∂μ, f x ∈ F) : (∫ x, f x ∂μ) ∈ closedConvexHull ℝ F :=
  convex_closedConvexHull.integral_mem isClosed_closedConvexHull
    (hf.mono (fun _ hx => subset_closedConvexHull (𝕜:=ℝ) hx)) hi



/-- Finite-volume current estimate including integrals over common axes.
The positive operator may have arbitrary trace, including zero. -/
theorem averaged_form (k : ℕ) (hp : 2 ≤ p) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L l M b m : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Cube.Rates.Window l M b A (t/u) h x p α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ Q ∈ closedConvexHull ℝ (portfolio he k l M b m A x),
      ∀ {ρ : Operator (Site L)}, MatrixState (spinOrder _) ρ →
        h * |value ρ Q| ≤ (m*h^2*Real.exp (71*δ*x))*ρ.trace.re +
          x^(-(1:ℝ)/3)/u * (value ρ (H (squareBox he) (spinOrder _) t u)
            - energy (squareBox he) (spinOrder _) t u ψ * ρ.trace.re) := by
  filter_upwards [common_axis k hp ha hd hd'] with x hw
  intro L l M b m A t u h he hu w ψ hg Q hQ ρ hρ
  have hh := (Real.exp_pos _).le.trans w.lo
  rw [← offset_trace]
  refine through_hull hh ?_ hQ
  intro F hF
  exact Bound.positive (hw he hu w hg F hF) hh hρ


end Canonical
end Hubbard.Electron

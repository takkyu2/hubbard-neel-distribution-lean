module

public import Hubbard.TensorRead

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

def functional (ψ : Ket X) : Operator X →ₗ[ℂ] ℂ where
  toFun := ev ψ
  map_add' := ev_add ψ
  map_smul' := ev_smul ψ

variable (ψ : Ket X)

def density (r : Space X) : ℝ := (ev ψ (sheet G o r)).re

@[fun_prop] theorem density_cont : Continuous (density G o ψ) :=
  Complex.continuous_re.comp ((functional ψ).continuous_of_finiteDimensional.comp (sheet_cont G o))

theorem positive_ev (r : Space X) : 0 ≤ ev ψ (sheet G o r) :=
  (sheet_positive G o r).dotProduct_mulVec_nonneg ψ

theorem density_nonneg (r : Space X) : 0 ≤ density G o ψ r :=
  (Complex.nonneg_iff.mp (positive_ev G o ψ r)).1

theorem density_real (r : Space X) : (density G o ψ r : ℂ) = ev ψ (sheet G o r) :=
  Complex.ext rfl (Complex.nonneg_iff.mp (positive_ev G o ψ r)).2

def outcomes (p : ProbabilityMeasure Axis) : Measure (Space X) :=
  (base X p).withDensity fun r => ENNReal.ofReal (density G o ψ r)

theorem expect (p : ProbabilityMeasure Axis) {f : Space X → ℂ} (hf : Continuous f) :
    (∫ r, f r ∂outcomes G o ψ p) = ev ψ (quantize G o p f) := by
  let L := (functional ψ).toContinuousLinearMap
  rw [outcomes,integral_withDensity_eq_integral_toReal_smul
    (density_cont G o ψ).measurable.ennreal_ofReal
      (ae_of_all _ (fun r => ENNReal.ofReal_lt_top))]
  refine Eq.trans ?_ (L.integral_comp_comm (int_symbol G o p hf))
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  change _ = ev ψ (f r • sheet G o r)
  dsimp only
  rw [ev_smul,ENNReal.toReal_ofReal (density_nonneg G o ψ r),Complex.real_smul,
    density_real,mul_comm]

theorem prob_outcomes (hp : Mixed.Uniform p) (hn : mass ψ = 1) :
    IsProbabilityMeasure (outcomes G o ψ p) := by
  have h := expect G o ψ p (f:=fun _ => 1) continuous_const
  rw [normalized G o hp,ev_one,hn,integral_const,Complex.real_smul,
    mul_one,Complex.ofReal_inj,measureReal_def] at h
  exact isProbabilityMeasure_iff.mpr ((ENNReal.toReal_eq_one_iff _).mp h)

theorem ex_real (p : ProbabilityMeasure Axis) {f : Space X → ℝ} (hf : Continuous f) :
    (∫ r, f r ∂outcomes G o ψ p) = (ev ψ (quantize G o p fun r => (f r:ℂ))).re := by
  have h := expect G o ψ p (f:=fun r => (f r:ℂ)) (by fun_prop)
  rw [integral_complex_ofReal] at h
  rw [← h,Complex.ofReal_re]

theorem two (hp : Mixed.Uniform p) (p₁ p₂ : Axis → ℂ) (hc : Continuous p₁)
    (hc' : Continuous p₂) (i j : X) (hij : i ≠ j) :
    quantize G o p (fun r => p₁ (r i) * p₂ (r j)) = read G o p i p₁ * read G o p j p₂ := by
  let f (u : X) := if u = i then p₁ else p₂
  have hf (u) : Continuous (f u) := by unfold f;split <;> assumption
  have h := tensor G o hp f hf [i,j] (by simp [hij])
  unfold Factor.sequence at h
  simpa [f,Ne.symm hij] using h

theorem one (hp : Mixed.Uniform p) (p₁ : Axis → ℂ) (hc : Continuous p₁) (i : X) :
    quantize G o p (fun r => p₁ (r i)) = read G o p i p₁ := by
  have h := tensor G o hp (fun _ => p₁) (fun _ => hc) [i] (by simp)
  unfold Factor.sequence at h
  simpa using h

end Readout
end Hubbard.Electron

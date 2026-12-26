module

public import Hubbard.FocusAligned

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY Finset
open scoped ComplexConjugate
namespace Hubbard.Electron
open Fermion
namespace Readout
open Rotations Record Record.Signal Trig
variable {X : Type} [Fintype X] {G : Lattice X} {a : Vector}
  {Y : Finset X} {H : ℕ} {b x ξ A B θ : ℝ} {f g : Space X → ℂ}

variable {L N m M K : ℕ} {he : Even (L+3)}

theorem tests_grid (hn : 0 < N) {F : ℕ → Space (Site L) → ℂ}
    (hf : ∀ n, Tests he m H M K A x (F n)) :
    Averaged he m H M K A x (Trig.average N F) := by
  let μ := (N:ENNReal)⁻¹ • (Measure.count : Measure (Fin N))
  have hp : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = _ from rfl,smul_apply,← coe_univ,Measure.count_apply_finset,card_univ,
      Fintype.card_fin,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  refine ⟨Fin N,inferInstance,μ,hp,fun i => ⟨F i,(hf i).cont⟩,?_,ae_of_all _ fun i => hf i,?_⟩
  · exact Integrable.of_finite
  funext t
  simp only [μ,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,integral_count,
    ContinuousMap.coe_mk,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i => F i t),Trig.average,div_eq_mul_inv,mul_comm]

/-- All labels use the same physical direction for a fixed grid point. -/
def GridTest (G : Lattice X) (u : ℝ → Vector) (Y : Finset X)
    (H N : ℕ) (θ ξ A : ℝ) (D : Space X → ℝ) : Prop :=
  ∃ F : ℕ → Space X → ℂ, (∀ i, Aligned G (u (Trig.node N i)) Y H θ ξ A (F i)) ∧
    (fun r => (D r:ℂ)) = Trig.average N F

variable {u : ℝ → Vector} {D : Space X → ℝ}

theorem GridTest.scale (h : GridTest G u Y H N θ ξ A D) (z : ℝ) :
    GridTest G u Y H N θ ξ (|z| * A) (fun t => z*D t) := by
  obtain ⟨F,hf,e⟩ := h
  refine ⟨_,fun i => (hf i).scale z,?_⟩
  funext t
  rw [Complex.ofReal_mul, show (D t:ℂ) = _ from congrFun e t]
  simp only [Trig.average,← mul_sum,mul_div_assoc]

theorem GridTest.mono (h : GridTest G u Y H N θ ξ A D) (h' : A ≤ B) :
    GridTest G u Y H N θ ξ B D := by
  obtain ⟨F,hf,e⟩ := h
  exact ⟨F,fun i => (hf i).mono h',e⟩

theorem GridTest.real {F : ℕ → Space X → ℂ}
    (hf : ∀ i, Aligned G (u (Trig.node N i)) Y H θ ξ A (fun r => ((F i r).re:ℂ))) :
    GridTest G u Y H N θ ξ A (fun t => (Trig.average N F t).re) := by
  refine ⟨_,hf,?_⟩
  funext r
  change ((Trig.average N F r).re:ℂ) = _
  rw [Trig.average,div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.re_sum,Complex.ofReal_sum,
    Trig.average,div_eq_mul_inv]

end Readout
end Hubbard.Electron

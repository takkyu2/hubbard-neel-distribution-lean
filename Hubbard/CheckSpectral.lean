module

public import Hubbard.CheckLattice
public import Hubbard.Born

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix
namespace Hubbard.Interface
open HalfFilled
variable {m : ℕ} {o : HalfFilled.Order m} {t u : ℝ} {i : HalfFilled.Box}
  {v w : HalfFilled.Ket m} {A : HalfFilled.Operator m} {μ : ProbabilityMeasure ℝ}

theorem born_weight {Y : Type} [Fintype Y] {ψ : XY.Wave Y} (hn : XY.mass ψ = 1) (σ : XY.Config Y) :
    (Electron.born ψ hn).weight σ = ‖ψ σ‖^2 := by
  simp [Law.weight,Electron.born,Law.ofWeights]

theorem spectral_iff (hn : XY.mass v = 1) :
    spectral v A μ ↔ Electron.Measured v A μ := by
  have he (U : Operator m) (r : Config (Mode m) → ℝ) (h : XY.mass (U *ᵥ v) = 1) :
      (↑((Electron.born (U *ᵥ v) h).measure r) : Measure ℝ) =
      ∑ σ, ENNReal.ofReal (‖(U *ᵥ v) σ‖^2) • Measure.dirac (r σ) := by
    unfold Law.measure
    simp only [ProbabilityMeasure.coe_mk,born_weight]
  constructor
  · rintro ⟨U,r,hU,hA,hμ⟩
    have h := (XY.act_norm (U := U) hU v).trans hn
    exact ⟨U,r,h,hU,hA,ProbabilityMeasure.toMeasure_injective (hμ.trans (he U r h).symm)⟩
  rintro ⟨U,r,h,hU,hA,rfl⟩
  exact ⟨U,r,hU,hA,he U r h⟩

theorem rep (i : Box) : Electron.Ground (lattice i.even) i.order i.t i.u i.v := i.rep
theorem att (i : Box) : Electron.Ground (lattice i.even) i.order i.t (-i.u) i.w := i.att

theorem pair (i : Box) : i.p = ↑((2/3:ℝ) * i.q) :=
  (Electron.pair_expansion i.order i.w).symm.trans (congrArg Complex.ofReal
    ((rep i).any_condensate (att i) (even_count i.even) (connected i.even) i.ht i.hu (matching i.even)))

theorem words (i : Box) (as : List Axis) : i.pairWord as = i.spinWord as :=
  (rep i).any_word (att i) (even_count i.even) (connected i.even) i.ht i.hu (matching i.even) as

theorem shiba_law (i : Box) {B : Operator i.index}
    (hm : Electron.Measured i.v (XY.act (Electron.shiba (lattice i.even) i.order) B) μ) :
    Electron.Measured i.w B μ := by
  have hg := Electron.shiba_gate (lattice i.even) i.order
  apply (Electron.Measured.pull hg hm).replace (att i).1
  intro k
  rw [(rep i).any_transfer (att i) (even_count i.even) (connected i.even) i.ht i.hu
    (matching i.even),XY.ev_post]
  rfl

theorem common_law (i : Box) (a : Axis) (ha : UnitAxis a) :
    ∃ μ, i.spinLaw a μ ∧ i.pairLaw a μ := by
  have h := (rep i).any_singlet (even_count i.even) (connected i.even) i.ht i.hu (matching i.even)
  have hm := h.measuredAlong (rep i).1 (lattice i.even) ha
  refine ⟨_,(spectral_iff (rep i).1).mpr hm,(spectral_iff (att i).1).mpr ?_⟩
  change Electron.Measured i.w (Electron.pseudoAlong (lattice i.even) i.order a) _
  apply shiba_law i
  rw [Electron.shiba_along]
  exact hm

theorem charge_law (i : Box) : ∃ ν, i.chargeLaw ν := by
  refine ⟨(Electron.born i.v (rep i).1).measure (fun σ => 2 * Electron.zValue (lattice i.even) σ),
    (spectral_iff (att i).1).mpr ?_⟩
  change Electron.Measured i.w (Electron.charge (lattice i.even) i.order) _
  apply shiba_law i
  rw [Electron.shiba_charge,Electron.Mz_read,← Complex.ofReal_ofNat (n := 2),Electron.read_scale]
  exact Electron.measured_read _ _ _

end Hubbard.Interface

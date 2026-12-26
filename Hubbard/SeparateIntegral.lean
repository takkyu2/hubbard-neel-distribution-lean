module

public import Hubbard.TallyLocal

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

variable {Y Z : Finset X} {f g : Space X → ℂ} {r r' : Space X}

open ProbabilityTheory

theorem separate_integral (p : ProbabilityMeasure Axis) {F H : Space X → Operator X}
    (hy : DependsOn F Y) (hz : DependsOn H Z) (hd : Disjoint Y Z)
    (cf : Continuous F) (ch : Continuous H) :
    (∫ r, F r * H r ∂base X p) = (∫ r, F r ∂base X p) * (∫ r, H r ∂base X p) := by
  let : Inhabited Axis := ⟨⟨(0,1),by simp⟩⟩
  let : MeasurableSpace (Operator X) := borel _
  let : BorelSpace (Operator X) := ⟨rfl⟩
  have he : iIndepFun (fun (j : X) (r : Space X) => r j) (base X p) :=
    iIndepFun_pi (X:=fun _ : X => id) (μ:=fun _ => ref p) (fun _ => aemeasurable_id)
  have hb := he.indepFun_finset _ _ hd (fun j => measurable_pi_apply j)
  have hi : IndepFun F H (base X p) := by
    have hx := hb.comp (cf.comp (Factor.continuous_fill Y)).measurable
      (ch.comp (Factor.continuous_fill Z)).measurable
    have eq {f : Space X → Operator X} {S : Finset X} (hf : DependsOn f S) :
        (fun r : Space X => f (Factor.fill S (fun j => r j))) = f := by
      funext r
      exact hf fun i hi => by simp [Factor.fill,show i ∈ S from hi]
    rw [← eq hy,← eq hz]
    exact hx
  exact hi.integral_bilin (cf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ch.integrable_of_hasCompactSupport (.of_compactSpace _)) (ContinuousLinearMap.mul ℝ _)

theorem quant_disjoint (h : MeasurePreserving opposite (ref p) (ref p))
    (hy : DependsOn f Y) (hz : DependsOn g Z) (hd : Disjoint Y Z)
    (cf : Continuous f) (cg : Continuous g) :
    quantize G o p (fun x => f x * g x) = quantize G o p f * quantize G o p g := by
  have hfg : Continuous (fun x => f x * g x) := cf.mul cg
  rw [← tally_integral G o h hfg,← tally_integral G o h cf,← tally_integral G o h cg,
    ← separate_integral p (tally_depends G o hy) (tally_depends G o hz) hd
      (tally_cont G o cf) (tally_cont G o cg)]
  simp_rw [tally_mul]

end Readout
end Hubbard.Electron

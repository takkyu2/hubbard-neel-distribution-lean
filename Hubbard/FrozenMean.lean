module

public import Hubbard.SeparateIntegral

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

variable (v : Ket X) {u : Space X → ℝ}

theorem tagged (h : MeasurePreserving opposite (ref p) (ref p))
    (hy : DependsOn u Y) (hz : DependsOn g Z) (hd : Disjoint Y Z) (cg : Continuous g)
    (r : Space X) :
    ev (ray G o v u r) (quantize G o p g) =
      ev v (tally G o (fun x => (u x:ℂ) * (u x:ℂ)) r * quantize G o p g) := by
  let d := fun x => (u x:ℂ)
  have hD : DependsOn d Y := fun _ _ e => congrArg Complex.ofReal (hy e)
  have ha : (tally G o d r)ᴴ = tally G o d r :=
    (binaryFrame G o r).diag_adj (fun q => u (record q r))
  change ev (tally G o d r *ᵥ v) _ = _
  rw [ev_post,ha,mul_assoc,← (tally_quant_comm G o h hD hz hd cg r).eq,
    ← mul_assoc,tally_mul]

theorem tagged_integral (h : MeasurePreserving opposite (ref p) (ref p))
    (hy : DependsOn u Y) (hz : DependsOn g Z) (hd : Disjoint Y Z)
    (cu : Continuous u) (cg : Continuous g) :
    (∫ r, ev (ray G o v u r) (quantize G o p g) ∂base X p) =
      ∫ r, (u r:ℂ)*(u r:ℂ)*g r ∂outcomes G o v p := by
  let d := fun x => (u x:ℂ) * (u x:ℂ)
  have hD : DependsOn d Y := fun _ _ e => congrArg (fun t : ℝ => (t:ℂ)*t) (hy e)
  have hc : Continuous d := by unfold d;fun_prop
  let L := (functional v).toContinuousLinearMap
  have hi : Integrable (tally G o d) (base X p) :=
    (tally_cont G o hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [tagged G o v h hy hz hd cg]
  rw [expect G o v p (by fun_prop),quant_disjoint G o h hD hz hd hc cg,
    ← tally_integral G o h hc,← integral_mul_const_of_integrable hi]
  exact L.integral_comp_comm (hi.mul_const _)

theorem tagged_real {d : Space X → ℝ}
    (h : MeasurePreserving opposite (ref p) (ref p))
    (hy : DependsOn u Y) (hz : DependsOn d Z) (hd : Disjoint Y Z)
    (cu : Continuous u) (cd : Continuous d) :
    (∫ r, (ev (ray G o v u r) (quantize G o p (fun x => d x))).re ∂base X p) =
      ∫ r, u r ^ 2 * d r ∂outcomes G o v p := by
  have hi := (continuous_ev (quantize G o p (fun x => d x))).comp (ray_cont G o v cu)
  have he := tagged_integral G o v h hy (g:=fun x => d x)
    (Z:=Z) (fun _ _ e => congrArg Complex.ofReal (hz e)) hd cu (by fun_prop)
  simp_rw [← Complex.ofReal_mul,← pow_two] at he
  rw [integral_complex_ofReal] at he
  exact (integral_re (hi.integrable_of_hasCompactSupport (.of_compactSpace _))).trans
    (congrArg Complex.re he)

end Readout
end Hubbard.Electron

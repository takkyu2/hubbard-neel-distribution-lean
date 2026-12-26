module

public import Hubbard.Ray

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

theorem atom_pair_zero {q q' : Config X} (hi : r i = r' i) (hq : q i ≠ q' i) :
    atom G o r q * atom G o r' q' = 0 := by
  have ha : atom G o r q * axisP G o i (r i) (q i) = atom G o r q := by
    simpa only [Matrix.conjTranspose_mul,atom_adj,axisP_adj] using
      congrArg Matrix.conjTranspose (fixed_atom G o r q i)
  rw [← ha,← fixed_atom G o r' q' i,hi,mul_assoc,← mul_assoc (axisP G o i (r' i) (q i)),
    axisP_table,ite_eq_right hq,zero_mul,mul_zero]

theorem tally_atom (hf : DependsOn f Y) (h : ∀ i ∈ Y, r i = r' i) (q : Config X) :
    tally G o f r * atom G o r' q = f (record q r') • atom G o r' q := by
  calc
    _ = ∑ a, f (record q r') • (atom G o r a * atom G o r' q) := by
      rw [tally,Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc]
      by_cases hh : ∀ i ∈ Y, a i = q i
      · rw [hf (x:=record a r) (y:=record q r') fun i hi => by
          simp only [record,h i hi,hh i hi]]
      push Not at hh
      obtain ⟨i,hi,hh⟩ := hh
      rw [atom_pair_zero G o (h i hi) hh,smul_zero,smul_zero]
    _ = _ := by rw [← Finset.smul_sum,← Finset.sum_mul,atom_sum,one_mul]

theorem tally_depends (hf : DependsOn f Y) : DependsOn (tally G o f) Y := by
  intro r r' hr
  calc
    _ = tally G o f r * ∑ q, atom G o r' q := by rw [atom_sum,mul_one]
    _ = _ := by rw [Finset.mul_sum];simp only [tally_atom G o hf hr];rfl

theorem tally_mul (f g : Space X → ℂ) (r : Space X) :
    tally G o f r * tally G o g r = tally G o (fun x => f x * g x) r := by
  have hf : DependsOn f (↑(Finset.univ : Finset X)) := fun x y he =>
    congrArg f (funext fun i => he i (Finset.mem_univ _))
  have hq := tally_atom G o (Y:=Finset.univ) (r:=r) (r':=r) hf (fun _ _ => rfl)
  conv_lhs => rhs;unfold tally
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [mul_smul_comm,hq,smul_smul,mul_comm]

theorem tally_comm (hy : DependsOn f Y) (hz : DependsOn g Z) (hd : Disjoint Y Z)
    (r r' : Space X) : Commute (tally G o f r) (tally G o g r') := by
  let u := Y.piecewise r r'
  have ey : tally G o f r = tally G o f u :=
    tally_depends G o hy fun i hi => by simp [u,show i ∈ Y from hi]
  have ez : tally G o g r' = tally G o g u :=
    tally_depends G o hz fun i hi => by
      simp [u,show i ∉ Y from fun hi' => Finset.disjoint_left.mp hd hi' hi]
  rw [ey,ez]
  show _ * _ = _ * _
  rw [tally_mul,tally_mul]
  simp only [mul_comm]

theorem tally_quant_comm (h : MeasurePreserving opposite (ref p) (ref p))
    (hy : DependsOn f Y) (hz : DependsOn g Z) (hd : Disjoint Y Z) (hg : Continuous g)
    (r : Space X) : Commute (tally G o f r) (quantize G o p g) := by
  have hi : Integrable (tally G o g) (base X p) :=
    (tally_cont G o hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← tally_integral G o h hg]
  show _ * _ = _ * _
  rw [← integral_const_mul_of_integrable hi,← integral_mul_const_of_integrable hi]
  exact integral_congr_ae (ae_of_all _ fun r' => (tally_comm G o hy hz hd r r').eq)

end Readout
end Hubbard.Electron

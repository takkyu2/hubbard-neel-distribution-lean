module

public import Hubbard.RadialRead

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

open Cube.Polynomial
open Record.Signal

theorem quant_add (p : ProbabilityMeasure Axis) {f g : Space X → ℂ} (hf : Continuous f)
    (hg : Continuous g) : quantize G o p (fun r => f r + g r) =
      quantize G o p f + quantize G o p g := by
  simp only [quantize,add_smul]
  exact integral_add (int_symbol G o p hf) (int_symbol G o p hg)

theorem quant_part (p : ProbabilityMeasure Axis) {f : Space X → ℂ} (hf : Continuous f)
    (im : Bool) : quantize G o p (fun r => (Cube.coordinate im (f r):ℂ)) =
      Cube.component im (quantize G o p f) := by
  have hg : Continuous (fun r => conj (f r)) := by fun_prop
  simp_rw [Cube.coordinate_recombine]
  cases im
  · simp only [Bool.false_eq_true,ite_false,Cube.component]
    rw [quant_scale,quant_add _ _ _ hf hg,quant_star _ _ _ hf]
  simp only [ite_true,Cube.component]
  rw [quant_scale,quant_sub _ _ _ hf hg,quant_star _ _ _ hf]

theorem cross_identity {i j : X} (h : i ≠ j) :
    sx o i * sy o j - sy o i * sx o j = (Complex.I/2) • Current.twist o i j := by
  have hc : Commute (minus o i) (plus o j) := by
    have ht : j ∉ ({i} : Finset X) := by simpa using h.symm
    exact Support.bil o (Finset.mem_singleton_self i) (Finset.mem_singleton_self i)
      false true j j true false ht ht
  simp only [sx,sy,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_sub,sub_mul,mul_add,
    Current.twist,hc.eq]
  module

theorem commute_phase {i j : X} (e : Phase X) (h : e.site ≠ i) (g : e.site ≠ j) :
    Commute (Current.twist o i j) (Phase.op o e) := by
  have hz : Commute (Current.twist o i j) (Current.Z o e.site) :=
    (show Commute _ _ from sub_eq_zero.mp (Current.twist_off o h g)).symm
  exact ((Commute.one_right _).smul_right _).add_right ((hz.smul_right _).smul_right _)

theorem component_current {i j : X} (P : Operator X)
    (hc : Commute (Current.twist o i j) P) (b : ℝ) (im : Bool) :
    Cube.component im ((Complex.I * (b:ℂ)) • (Current.twist o i j * P)) =
    Complex.I • ((b:ℂ) • (Current.twist o i j * Cube.component im P)) := by
  have had : (Current.twist o i j * P)ᴴ = -(Current.twist o i j * Pᴴ) := by
    rw [hc.eq,Matrix.conjTranspose_mul,Current.twist_adj,neg_mul]
  simp only [Cube.component,Matrix.conjTranspose_smul,had,Complex.star_def,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  cases im <;> simp only [Bool.false_eq_true,ite_false,ite_true,Matrix.mul_smul,
    mul_add,mul_sub] <;> module

theorem attach (hp : Mixed.Uniform p) {i j : X} {l : List X} (hl : (i::j::l).Nodup)
    {f g : Axis → ℂ} {z : X → Axis → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ x, Continuous (z x)) :
    quantize G o p (fun r => f (r i) * (g (r j) * Factor.sequence z l r)) =
    read G o p i f * (read G o p j g * (l.map fun x => read G o p x (z x)).prod) := by
  have hs := List.nodup_cons.mp hl
  obtain ⟨hij,hi⟩ := (not_or.mp (mt List.mem_cons.mpr hs.1))
  have hj := (List.nodup_cons.mp hs.2).1
  let u (x : X) := if x=i then f else if x=j then g else z x
  have hu (x) : Continuous (u x) := by unfold u;split;exact hf;split;exact hg;exact hz x
  have hr : ∀ x ∈ l, u x = z x := by
    intro x hx
    have a : x ≠ i := by rintro rfl;contradiction
    have b : x ≠ j := by rintro rfl;contradiction
    simp [u,a,b]
  have hu' : Factor.sequence u l = Factor.sequence z l := by
    funext r
    exact congrArg List.prod (List.map_congr_left (fun x hx => by rw [hr x hx]))
  have he := tensor G o hp u hu _ hl
  change quantize G o p (fun r => u i (r i)*(u j (r j)*Factor.sequence u l r)) = _ at he
  rw [hu',List.map_cons,List.map_cons,List.map_congr_left (l:=l)
    (g:=fun x => read G o p x (z x)) (fun x hx => by rw [hr x hx])] at he
  rw [show u i = f by simp [u],show u j = g by simp [u,Ne.symm hij]] at he
  exact he

end Readout
end Hubbard.Electron

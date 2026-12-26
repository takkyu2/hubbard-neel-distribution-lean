module

public import Hubbard.CrossRead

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

open Cube.Polynomial Record.Signal

variable (α : X → ℝ) (i j : X) (l : List X)

def carrier (k : X) := wave (3*α k/2)

omit [Fintype X] in
@[fun_prop] theorem cont_carrier (k : X) : Continuous (carrier α k) := cont_wave _

def beam (a b : Axis → ℝ) (r : Space X) :=
  coord a (α i) (r i) * (coord b (α j) (r j) * Factor.sequence (carrier α) l r)

def oriented (r : Space X) := beam α i j l nx ny r - beam α i j l ny nx r

def emitList (p : ProbabilityMeasure Axis) :=
  l.map fun k => emitter G p k (α k)

def output (p : ProbabilityMeasure Axis) :=
  ((emitList G α l p).map (Phase.op o)).prod

def factor (p : ProbabilityMeasure Axis) := mark G p i (α i) * mark G p j (α j) / 2

omit [Fintype X] in
@[fun_prop] theorem beam_cont {a b : Axis → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (beam α i j l a b) := by
  unfold beam
  have := Factor.continuous_sequence (cont_carrier α) l
  fun_prop

omit [Fintype X] in
@[fun_prop] theorem oriented_cont : Continuous (oriented α i j l) :=
  (beam_cont _ _ _ _ cont_x cont_y).sub (beam_cont _ _ _ _ cont_y cont_x)

variable (hp : Mixed.Uniform p) (hl : (i::j::l).Nodup)

include hp in
theorem served : (l.map fun k => read G o p k (carrier α k)).prod = output G o α l p := by
  simp only [output,emitList,List.map_map,Function.comp_def,carrier,bare G o hp]

include hp hl

theorem orient_quant : quantize G o p (oriented α i j l) =
    (Complex.I * (factor G α i j p:ℂ)) • (Current.twist o i j * output G o α l p) := by
  have hij : i ≠ j := by
    rintro rfl;simp at hl
  unfold oriented
  rw [quant_sub G o p (beam_cont _ _ _ _ cont_x cont_y) (beam_cont _ _ _ _ cont_y cont_x)]
  unfold beam
  rw [attach G o hp hl (coord_cont cont_x _) (coord_cont cont_y _) (cont_carrier α),
    attach G o hp hl (coord_cont cont_y _) (coord_cont cont_x _) (cont_carrier α),
    horizontal G o hp,lateral G o hp,lateral G o hp,horizontal G o hp,served G o α l hp]
  rw [← mul_assoc,← mul_assoc,← sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← smul_sub,cross_identity o hij]
  simp only [factor,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Matrix.smul_mul,smul_smul]
  congr 1
  ring

omit hp in
theorem off (p : ProbabilityMeasure Axis) : Commute (Current.twist o i j) (output G o α l p) := by
  apply Commute.list_prod_right
  intro A hA
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hA
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  obtain ⟨hi,hj⟩ := List.nodup_cons.mp hl
  refine commute_phase o _ ?_ ?_
  · change k ≠ i
    rintro rfl
    exact hi (List.mem_cons_of_mem _ hk)
  change k ≠ j
  rintro rfl
  exact (List.nodup_cons.mp hj).1 hk

theorem real_quant (im : Bool) :
    quantize G o p (fun r => (Cube.coordinate im (oriented α i j l r):ℂ)) =
    Complex.I • ((factor G α i j p:ℂ) • Signal.term o i j [] (emitList G α l p) im) := by
  rw [quant_part G o p (oriented_cont _ _ _ _),orient_quant G o α i j l hp hl,
    component_current o _ (off G o α i j l hl p)]
  simp [Signal.term,diagonalFactors,output]

end Readout
end Hubbard.Electron

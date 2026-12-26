module

public import Hubbard.AxisCurrent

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

open Record.Signal

def Packet.atAxis (v : Packet X) (a : Vector) (Y : Finset X) (r : Space X) : ℂ :=
  (Cube.coordinate v.im ((wedge a (r v.i) (r v.j):ℂ) *
    Complex.exp ((↑(∑ k ∈ Y, v.α k * axisValue a (r k)) : ℂ) * Complex.I)):ℂ)

omit [Fintype X] in
@[fun_prop] theorem Packet.axis_cont (v : Packet X) (a : Vector) (Y : Finset X) :
    Continuous (v.atAxis a Y) := by
  unfold Packet.atAxis Cube.coordinate wedge axisValue
  split <;> fun_prop

omit [Fintype X] in
theorem Packet.shift (v : Packet X) (θ φ : ℝ) (Y : Finset X) (r : Space X) :
    v.atAxis (pole θ φ) Y (turnAll θ φ r) = v.evaluate Y r := by
  simp only [Packet.atAxis,turnAll,current_axis,current_cross,Packet.evaluate,symbol]

def Aligned (a : Vector) (Y : Finset X) (H : ℕ) (θ ξ A : ℝ) (f : Space X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → Packet X) (z : I → ℝ),
    (∀ n, (v n).Valid G Y H θ ξ) ∧ (∑ n, |z n|) ≤ 2*A ∧
    f = fun r => ∑ n, (z n:ℂ) * (v n).atAxis a Y r

variable {G} {a : Vector} {Y : Finset X} {H : ℕ} {b ξ A : ℝ} {f : Space X → ℂ}

theorem Aligned.cont (h : Aligned G a Y H b ξ A f) : Continuous f := by
  obtain ⟨I,F,v,z,_,_,rfl⟩ := h
  fun_prop

theorem Aligned.mix {θ φ : ℝ} (h : Aligned G (pole θ φ) Y H b ξ A f) :
    Mixture G Y H b ξ A (fun r => f (turnAll θ φ r)) := by
  obtain ⟨I,F,v,z,hv,hz,rfl⟩ := h
  exact ⟨I,F,v,z,hv,hz,by simp only [Packet.shift]⟩

theorem Aligned.operators {θ φ : ℝ} (h : Aligned G (pole θ φ) Y H b ξ A f)
    (hp : Mixed.Uniform p) : ∃ V, Family G Y 0 H b ξ A V ∧
      quantize G (spinOrder _) p f =
        act (rotateSpin (spinOrder _) θ φ) (Complex.I • V) := by
  obtain ⟨V,hV,he⟩ := (h.mix).family hp
  refine ⟨V,hV,?_⟩
  rw [← he]
  exact change_axis _ _ hp _ _ h.cont (fun _ => rfl)

variable {I : Type} [Fintype I] {L M B : ℕ} {x : ℝ}

theorem portfolio (he : Even (L+3)) (hp : Mixed.Uniform p) (ha : Direction a)
    (Y : I → Finset (Site L)) (F : I → Space (Site L) → ℂ)
    (hv : ∀ i, Aligned (squareBox he) a (Y i) H (x^((-86:ℝ)/100)) (x^((109:ℝ)/100)) A (F i))
    (hc : ∀ v, (Cube.labels Y v).card ≤ B) (hm : ∀ i, (Y i).card ≤ M) :
    quantize (squareBox he) (spinOrder _) p (fun r => ∑ i, F i r) ∈
      Canonical.portfolio he 0 H M B (Fintype.card I) A x := by
  obtain ⟨θ,φ,rfl⟩ := pole_all ha
  choose V hV heq using fun i => (hv i).operators hp
  refine ⟨I,inferInstance,Y,V,θ,φ,rfl,hV,hc,hm,?_⟩
  simp only [quant_sum _ _ p F (fun i => (hv i).cont),heq,Finset.smul_sum,act_sum]

/-- One common axis per realization. The support, paths and coefficients may
change between realizations. -/
def Tests (he : Even (L+3)) (m H M B : ℕ) (A x : ℝ) (f : Space (Site L) → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : Vector)
    (Y : I → Finset (Site L)) (F : I → Space (Site L) → ℂ),
      Fintype.card I = m ∧ Direction a ∧
      (∀ i, Aligned (squareBox he) a (Y i) H (x^((-86:ℝ)/100)) (x^((109:ℝ)/100)) A (F i)) ∧
      (∀ v, (Cube.labels Y v).card ≤ B) ∧ (∀ i, (Y i).card ≤ M) ∧
      f = fun r => ∑ i, F i r

variable {m : ℕ} {he : Even (L+3)} {g : Space (Site L) → ℂ}

theorem Tests.cont (h : Tests he m H M B A x g) : Continuous g := by
  obtain ⟨I,F,a,Y,W,_,_,hv,_,_,rfl⟩ := h
  exact continuous_finsetSum _ (fun i _ => (hv i).cont)

theorem Tests.mem (h : Tests he m H M B A x g) (hp : Mixed.Uniform p) :
    quantize (squareBox he) (spinOrder _) p g ∈ Canonical.portfolio he 0 H M B m A x := by
  obtain ⟨I,F,a,Y,W,rfl,ha,hv,hc,hm,rfl⟩ := h
  exact portfolio he hp ha Y W hv hc hm

end Readout
end Hubbard.Electron

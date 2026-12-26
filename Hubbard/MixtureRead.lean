module

public import Hubbard.WithinRead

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


theorem quant_sum (p : ProbabilityMeasure Axis) {I : Type} [Fintype I]
    (f : I → Space X → ℂ) (hf : ∀ i, Continuous (f i)) :
    quantize G o p (fun r => ∑ i, f i r) = ∑ i, quantize G o p (f i) := by
  simp only [quantize,Finset.sum_smul]
  exact integral_finsetSum _ (fun i _ => int_symbol G o p (hf i))

structure Packet (X : Type) where
  i : X
  j : X
  α : X → ℝ
  d : ℕ
  im : Bool

namespace Packet

variable (v : Packet X) (Y : Finset X) (H : ℕ) (θ ξ : ℝ)

structure Valid : Prop where
  path : Current.Walk G Y v.i v.j v.d
  short : 4*v.d+1 ≤ H
  small : ∀ x ∈ Y, |v.α x| ≤ θ
  total : ∑ x ∈ Y, |v.α x| ≤ ξ

def coeff (p : ProbabilityMeasure Axis) := factor G v.α v.i v.j p

def target (p : ProbabilityMeasure Axis) := entry G v.α v.i v.j Y p v.im v.d

def evaluate (r : Space X) : ℂ := (Cube.coordinate v.im (symbol v.α v.i v.j Y r):ℂ)

omit [Fintype X] in
@[fun_prop] theorem eval_cont : Continuous (v.evaluate Y) := by
  unfold evaluate Cube.coordinate
  split <;> fun_prop

variable {G v Y H θ ξ} (hp : Mixed.Uniform p)
include hp

theorem Valid.evaluate (h : v.Valid G Y H θ ξ) :
    quantize G o p (v.evaluate Y) =
      Complex.I • ((v.coeff G p:ℂ) • (v.target G Y p).toOp o) := by
  obtain ⟨hij,hi,hj⟩ := path_data G _ _ Y h.path
  exact read_entry G o v.α _ _ _ hij hi hj hp v.im v.d

theorem Valid.admits (h : v.Valid G Y H θ ξ) :
    (v.target G Y p).Within G Y 0 H θ ξ :=
  admissible G v.α v.i v.j Y hp v.im h.path h.short h.small h.total

end Packet

def Mixture (G : Lattice X) (Y : Finset X) (H : ℕ) (θ ξ A : ℝ) (f : Space X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → Packet X) (z : I → ℝ),
    (∀ n, (v n).Valid G Y H θ ξ) ∧ (∑ n, |z n|) ≤ 2*A ∧
    f = fun r => ∑ n, (z n:ℂ) * (v n).evaluate Y r

variable {G} {Y : Finset X} {H : ℕ} {θ ξ A : ℝ} {f : Space X → ℂ}

theorem Mixture.cont (h : Mixture G Y H θ ξ A f) : Continuous f := by
  obtain ⟨I,F,v,z,_,_,rfl⟩ := h
  fun_prop

theorem Mixture.family (h : Mixture G Y H θ ξ A f) (hp : Mixed.Uniform p) :
    ∃ V, Signal.Family G Y 0 H θ ξ A V ∧
      quantize G (spinOrder _) p f = Complex.I • V := by
  obtain ⟨I,F,v,z,hv,hz,rfl⟩ := h
  let b (n : I) := z n * (v n).coeff G p
  let e (n : I) := (v n).target G Y p
  refine ⟨∑ n, (b n:ℂ) • (e n).toOp (spinOrder _),⟨I,F,e,b,fun n => (hv n).admits hp,?_,rfl⟩,?_⟩
  · calc
      _ ≤ ∑ n, |z n| * (1/2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [show (e n).volume = 1 from rfl,mul_one]
        unfold b
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (factor_bound G _ _ _ hp) (abs_nonneg _)
      _ ≤ A := by rw [← Finset.sum_mul];linarith
  rw [quant_sum G _ p (fun n r => (z n:ℂ) * (v n).evaluate Y r) (fun _ => by fun_prop),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [quant_scale,(hv n).evaluate _ hp]
  simp only [b,e,Complex.ofReal_mul,smul_smul]
  congr 1
  ring

end Readout
end Hubbard.Electron

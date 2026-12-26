module

public import Hubbard.OrientedRead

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

variable (α : X → ℝ) (i j : X) (Y : Finset X)

def remSites := ((Y.erase i).erase j).toList

def symbol (r : Space X) : ℂ :=
  ((mx (r i)*my (r j) - my (r i)*mx (r j) : ℝ):ℂ) *
    Complex.exp ((↑(∑ k ∈ Y, α k * mz (r k)) : ℂ) * Complex.I)

omit [Fintype X] in
@[fun_prop] theorem symbol_cont : Continuous (symbol α i j Y) := by unfold symbol;fun_prop

omit [Fintype X] in
theorem wave_eval (r : Space X) (k : X) :
    carrier α k (r k) = Complex.exp ((↑(α k * mz (r k)) : ℂ) * Complex.I) := by
  unfold carrier wave mz
  congr 3
  ring

omit [Fintype X] in
theorem phase_exp (r : Space X) :
    Complex.exp ((↑(∑ k ∈ Y, α k * mz (r k)) : ℂ) * Complex.I) =
    ∏ k ∈ Y, carrier α k (r k) := by
  simp_rw [Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,wave_eval]

variable (hij : i ≠ j) (hi : i ∈ Y) (hj : j ∈ Y)

omit [Fintype X] in
include hij in
theorem distinct : (i::j::remSites i j Y).Nodup := by
  simp [remSites,hij,Finset.nodup_toList]

omit [Fintype X] in
include hij hi hj in
theorem as_oriented : symbol α i j Y = oriented α i j (remSites i j Y) := by
  funext r
  have hk : j ∈ Y.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  rw [symbol,phase_exp,← Finset.mul_prod_erase Y _ hi,← Finset.mul_prod_erase _ _ hk]
  unfold oriented beam Factor.sequence remSites
  rw [Finset.prod_map_toList]
  simp only [coord,mx,my,carrier,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

def entry (p : ProbabilityMeasure Axis) (im : Bool) (d : ℕ) : Entry X :=
  ⟨i,j,[],emitList G α (remSites i j Y) p,im,d⟩

variable (hp : Mixed.Uniform p)
include hp

omit [Fintype X] in
theorem factor_bound : |factor G α i j p| ≤ 1/2 := by
  rw [factor,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (estimate_mark G hp i _) (abs_nonneg _)).trans
    ((one_mul _).trans_le (estimate_mark G hp j _))) (by norm_num)

include hij hi hj in
theorem read_entry (im : Bool) (d : ℕ) :
    quantize G o p (fun r => (Cube.coordinate im (symbol α i j Y r):ℂ)) =
    Complex.I • ((factor G α i j p:ℂ) • (entry G α i j Y p im d).toOp o) := by
  rw [as_oriented _ _ _ _ hij hi hj]
  exact real_quant G o α i j _ hp (distinct i j Y hij) im

end Readout
end Hubbard.Electron

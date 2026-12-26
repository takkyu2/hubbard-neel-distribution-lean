module

public import Hubbard.RawTests

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

variable {m n : ℕ} (G : Lattice X) (t u e τ : ℝ)

theorem repeat_cell (b : Mask X) (k : ℕ) :
    cell G t u e b τ ^ k = cell G t u e b (k*τ) := by
  let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
  unfold cell Flow.U
  rw [← exp_nsmul,mul_smul,Nat.cast_smul_eq_nsmul]

theorem replicate_schedule (b : Schedule X m) (k : ℕ) :
    action G t u e (fun i : Fin (m*k) => b i.divNat) τ =
      action G t u e b (k*τ) := by
  have hd (i : Fin m) (j : Fin k) (h : i.val*k+j.val < m*k) :
      (⟨i.val*k+j.val,h⟩ : Fin (m*k)).divNat = i := by
    apply Fin.ext
    change (i.val*k+j.val) / k = i.val
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,
      Nat.add_zero]
  rw [action,action,List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  simp only [Function.comp_def,hd,List.ofFn_const,List.prod_replicate,repeat_cell]

namespace Test

def dilate (k : ℕ) (F : Test X m) : Test X (m*k) :=
  ⟨F.I,F.fin,F.coeff,fun i j => F.mask i j.divNat⟩

omit [Fintype X] in
theorem var_dilate (F : Test X m) (k : ℕ) : (F.dilate k).variation = F.variation := rfl

omit [Fintype X] in
theorem Local.dilate {F : Test X m} {Ω : Set X} (h : F.Local Ω) (k : ℕ) :
    (F.dilate k).Local Ω := fun i j => h i j.divNat

theorem out_dilate (F : Test X m) (k : ℕ) :
    (F.dilate k).output G t u e τ = F.output G t u e (k*τ) := by
  unfold output dilate
  dsimp only
  exact Finset.sum_congr rfl fun i _ => congrArg ((F.coeff i:ℂ) • ·)
    (replicate_schedule G t u e τ (F.mask i) k)

theorem out_one (k : ℕ) :
    (unit (1 : Schedule X k)).output G t u e τ = Flow.U (-generator G t u e) (k*τ) := by
  rw [out_unit,action]
  change (List.ofFn fun _ : Fin k => cell G t u e 1 τ).prod = _
  rw [List.ofFn_const,List.prod_replicate,repeat_cell,cell_one]

variable {N : ℕ}

def pad (k : ℕ) (F : Test X m) : Test X (k+m+k) :=
  ((unit 1).follow F).follow (unit 1)

omit [Fintype X] in
theorem var_pad (F : Test X m) (k : ℕ) : (F.pad k).variation = F.variation := by
  simp [pad,var_follow,var_unit]

omit [Fintype X] in
theorem Local.pad {F : Test X m} {Ω : Set X} (h : F.Local Ω) (k : ℕ) :
    (F.pad k).Local Ω := ((local_one _ _).follow h).follow (local_one _ _)

theorem out_pad (F : Test X m) (k : ℕ) :
    (F.pad k).output G t u e τ =
      Flow.U (-generator G t u e) (k*τ) * F.output G t u e τ *
        Flow.U (-generator G t u e) (k*τ) := by
  rw [pad,out_follow,out_follow,out_one]

theorem pad_size (j : Fin n) (N : ℕ) :
    N*(n-(j.val+1)) + 2*N*(j.val+1) + N*(n-(j.val+1)) = 2*N*n := by
  conv => rhs; rw [← Nat.sub_add_cancel (show j.val+1 ≤ n from j.isLt)]
  ring

def sample (F : Test X (2*N)) (j : Fin n) : Test X (2*N*n) :=
  ((F.dilate (j.val+1)).pad (N*(n-(j.val+1)))).shift (pad_size j N)

omit [Fintype X] in
theorem var_sample (F : Test X (2*N)) (j : Fin n) : (F.sample j).variation = F.variation := by
  simp only [sample,var_shift,var_pad,var_dilate]

omit [Fintype X] in
theorem Local.sample {Ω : Set X} {F : Test X (2*N)} (h : F.Local Ω) (j : Fin n) :
    (F.sample j).Local Ω := ((h.dilate _).pad _).shift _

theorem out_sample (F : Test X (2*N)) (j : Fin n) :
    (F.sample j).output G t u e τ =
      Flow.U (-generator G t u e) (N*n*τ - N*((j.val+1 : ℝ)*τ)) *
        F.output G t u e ((j.val+1 : ℝ)*τ) *
        Flow.U (-generator G t u e) (N*n*τ - N*((j.val+1 : ℝ)*τ)) := by
  have hw : (↑(N*(n-(j.val+1))) : ℝ)*τ = N*n*τ - N*((j.val+1 : ℝ)*τ) := by
    rw [Nat.cast_mul,Nat.cast_sub j.isLt,Nat.cast_succ]
    ring
  simp only [sample,out_shift,out_pad,out_dilate,hw,Nat.cast_add,Nat.cast_one]

end Test
end Record
end Hubbard.Electron

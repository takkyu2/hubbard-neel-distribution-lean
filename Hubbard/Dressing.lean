module

public import Hubbard.Dilation
public import Hubbard.Mesh
public import Hubbard.LocalGrowth

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace

namespace Hubbard.Motion

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def centered (A : B) (L : List B) (N : ℕ) (z : ℂ) :=
  U A (-(N*z)) * ordered A L z * U A (-(N*z))

theorem centered_entire (A : B) (L : List B) (N : ℕ) :
    Differentiable ℂ (centered A L N) := by
  have hu (H : B) : Differentiable ℂ (U H) := fun z => (deriv H z).differentiableAt
  have hp (l : List B) : Differentiable ℂ (ordered A l) := by
    induction l with
    | nil => exact differentiable_const _
    | cons V l ih => exact (hu _).mul ih
  have hh := (hu A).comp (differentiable_id.const_mul (N:ℂ)).neg
  exact (hh.mul (hp L)).mul hh

variable [NormOneClass B]
theorem centered_le {A : B} {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    {L : List B} (h : ∀ V ∈ L, Growth A V C K) {N : ℕ} (hl : L.length = 2*N)
    {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hw : 3*N*r*K ≤ 1/2) (hr : 2*C*r ≤ 1/2) :
    ‖centered A L N z‖ ≤ 2^(2*N) := by
  have he : centered A L N z = relative A L (-(N*z)) z := by
    unfold centered relative
    rw [hl,Nat.cast_mul,Nat.cast_ofNat,show -((N:ℂ)*z)+2*N*z = N*z by ring]
  rw [he,← hl]
  apply relative_le hc hk h
  · rw [hl,norm_neg,norm_mul,Complex.norm_natCast,Nat.cast_mul,Nat.cast_ofNat]
    apply le_trans _ hw
    rw [← add_mul,show (N:ℝ)+2*N = 3*N by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) hk
  exact le_trans (mul_le_mul_of_nonneg_left hz (by positivity)) hr

end Hubbard.Motion

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

theorem U_real (A : Operator X) (x : ℝ) : Motion.U A x = Flow.U A x := by
  simp only [Motion.U,Flow.U,Complex.coe_smul]

theorem U_add (A : Operator X) (x y : ℝ) :
    Flow.U A (x+y) = Flow.U A x * Flow.U A y := by
  rw [← U_real,Complex.ofReal_add,Motion.U_add,U_real,U_real]

theorem U_cont (A : Operator X) : Continuous (Flow.U A) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_exp_smul_const A x).continuousAt

variable {m N n : ℕ}
def offsets (u : ℝ) (s : Schedule X m) : List (Operator X) :=
  List.ofFn fun i => ((u:ℂ)/2) • potential (s i)

theorem offsets_length (u : ℝ) (s : Schedule X m) :
    (offsets u s).length = m := List.length_ofFn

theorem ordered_eq (G : Lattice X) (t u e τ : ℝ) (s : Schedule X m) :
    Motion.ordered (-generator G t u e) (offsets u s) τ =
      action G t u e s τ := by
  simp only [Motion.ordered,offsets,List.map_ofFn,Function.comp_def,U_real,action,cell,drive]

namespace Test

def response (G : Lattice X) (t u e : ℝ) (F : Test X (2*N)) (z : ℂ) : Operator X :=
  ∑ i, (F.coeff i:ℂ) •
    Motion.centered (-generator G t u e) (offsets u (F.mask i)) N z

theorem response_real (G : Lattice X) (t u e τ : ℝ) (F : Test X (2*N)) :
    response G t u e F τ = Flow.U (-generator G t u e) (-(N*τ)) *
      F.output G t u e τ * Flow.U (-generator G t u e) (-(N*τ)) := by
  have he : -((N:ℂ)*τ) = (↑(-(N*τ)) : ℂ) := by push_cast; rfl
  simp only [response,Motion.centered,he,U_real,ordered_eq,output,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]

variable {L : ℕ} (he : Even (L+3)) (t u e : ℝ)

open Support
theorem Sparse.bounds {F : Test (Site L) m} (h : F.Sparse)
    (i : F.I) (V) (hv : V ∈ offsets u (F.mask i)) :
    Motion.Growth (-generator (squareBox he) t u e) V (2*|u|) (rate t u) := by
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
  rcases h i j with hz|⟨p,hp⟩
  · simp only [hz,potential_one,smul_zero]
    intro n
    rw [map_zero,norm_zero]
    have hk := rate_nonneg t u
    positivity
  rw [hp,neg_potential,smul_smul,show (u:ℂ)/2*(-2) = -u by ring]
  exact clock he t u e p

theorem disk {F : Test (Site L) (2*N)} (h : F.Sparse) {r : ℝ}
    (hr : 3*N*r*rate t u ≤ 1/2) (hu : 4*|u| * r ≤ 1/2) :
    Mesh.Disk (response (squareBox he) t u e F) r (F.variation*2^(2*N)) := by
  constructor
  · exact Differentiable.fun_sum (fun i _ => (differentiable_const (F.coeff i:ℂ)).smul
      (Motion.centered_entire _ _ _))
  intro z hz
  rw [response,variation,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Motion.centered_le (by positivity : 0 ≤ 2*|u|)
    (rate_nonneg t u) (h.bounds he t u e i) (offsets_length _ _) hz.le hr
    (by linarith only [hu])) (abs_nonneg _)

end Test
end Record
end Hubbard.Electron

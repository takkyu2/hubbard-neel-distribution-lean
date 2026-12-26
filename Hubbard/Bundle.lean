module

public import Hubbard.Budget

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

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]

variable (h : ℝ) (F : I → Test X m)

def factor (p : Σ i, (F i).I) := h*(F p.1).coeff p.2

def signs (p : Σ i, (F i).I) := lift ((F p.1).mask p.2)

omit [Fintype I] [Fintype X] in
theorem local_signs (Y : I → Finset X) (hf : ∀ i, (F i).Local (Y i))
    (p : Σ i, (F i).I) : Local (Y p.1) (signs F p) := by
  intro x hx a l
  have he := (hf p.1 p.2 l (x,a)).2 hx
  simp only [signs,lift,he,ite_true]

omit [Fintype X] in
theorem weights (Y : I → Finset X) (hf : ∀ i, (F i).Local (Y i))
    {W : ℝ} (hw : ∀ i, (F i).variation ≤ W) (hw' : 0 ≤ W)
    {b : ℕ} (hb : ∀ x, (labels Y x).card ≤ b) (hh : 0 ≤ h) (x : X) :
    weightOn (factor h F) (signs F) x ≤ h*W*b := by
  have hi (i : I) :
      ∑ j : (F i).I, (if visits {x} (signs F ⟨i,j⟩) then |factor h F ⟨i,j⟩| else 0) ≤
        if i ∈ labels Y x then h*W else 0 := by
    split
    · apply le_trans _ (mul_le_mul_of_nonneg_left (hw i) hh)
      unfold Test.variation
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [factor,abs_mul,abs_of_nonneg hh]
      split <;> [exact le_rfl; positivity]
    rename_i hn
    have hx : x ∉ Y i := mt (mem_labels _ _ _).mpr hn
    have hz (j : (F i).I) : ¬visits {x} (signs F ⟨i,j⟩) := by
      rintro ⟨y,hy,a,l,hl⟩
      rw [Finset.mem_singleton.mp hy] at hl
      exact hl (local_signs F Y hf ⟨i,j⟩ x hx a l)
    simp [hz]
  let p := fun i => visits {x} (signs F i)
  unfold weightOn Flip.density
  rw [← Finset.sum_subtype (p:=p) (Finset.univ.filter p) (by simp) (fun i => |factor h F i|),
    Finset.sum_filter,Fintype.sum_sigma]
  apply (Finset.sum_le_sum fun i _ => hi i).trans
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,mul_comm]
  gcongr
  exact hb x

variable (G : Lattice X) (t u e τ : ℝ) (d : ℕ)

def error (P : Operator X) (T : Test X m) : Family (m:=m) X :=
  placed G t u e τ m d P -
    ∑ j, ((T.coeff j):ℂ) • ratio G t u e τ (lift (T.mask j))

theorem error_eq (P : Operator X) (T : Test X m) (s : Signs X m) :
    error G t u e τ d P T s * table G t u e τ s =
      table G t u e τ s * charge G t u e τ d P -
      ∑ j, ((T.coeff j):ℂ) • table G t u e τ (lift (T.mask j)*s) := by
  simp only [error,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,sub_mul,Finset.sum_mul,
    smul_mul_assoc,placed_eq,ratio_eq]

theorem identity (P : I → Operator X) :
    Residual (source (Operator X) (factor h F) (signs F)) (table G t u e τ)
      (∑ i, ((h:ℂ)*Complex.I) • error G t u e τ d (P i) (F i))
      (∑ i, ((h:ℂ)*Complex.I) • charge G t u e τ d (P i)) := by
  intro s
  rw [source_apply,Fintype.sum_sigma,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_mul_assoc,error_eq,smul_sub,mul_smul_comm,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  simp only [signs,factor,Complex.ofReal_mul,mul_right_comm]

theorem first_error (P : Operator X) (T : Test X m) {Ω : Set X} (hl : T.Local Ω) :
    error G t u e τ d P T 1 * Flow.U (-generator G t u e) (m*τ) =
      Flow.U (-generator G t u e) (m*τ) * charge G t u e τ d P -
      T.output G t u e τ := by
  have hi := error_eq G t u e τ d P T 1
  rw [first] at hi
  simpa only [mul_one,table,lift_test hl,Test.output] using hi

end Cube
end Record
end Hubbard.Electron

module

public import Hubbard.PathBudget
public import Hubbard.Marking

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
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

omit [Fintype I] in
theorem powers {J : Type} [Fintype J] (T : J → Op X) {w : J → I → ℂ}
    (hw : ∀ j, w j ∈ M) (n : ℕ) :
    Simple M ((fun i => paths T (fun j => w j i)) ^ n) ‖plain T ^ n‖ := by
  suffices h : ∃ (H : Type) (_ : Fintype H) (U : H → Op X) (v : H → I → ℂ),
      (∀ j, v j ∈ M) ∧ plain U = plain T ^ n ∧
      ∀ i, paths T (fun j => w j i) ^ n = paths U (fun j => v j i) by
    obtain ⟨H,_,U,v,hv,hu,hf⟩ := h
    exact ⟨H,inferInstance,U,U,v,hv,le_of_eq (congrArg norm hu),
      le_of_eq (congrArg norm hu),fun i => by rw [Pi.pow_apply]; exact hf i⟩
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,fun _ => M.one_mem,?_,fun _ => ?_⟩
    · simp [plain_eq,cp_one]
    · simp [paths,cp_one]
  | succ n ih =>
    obtain ⟨H,_,U,v,hv,hu,hf⟩ := ih
    refine ⟨H × J,inferInstance,chain U T,fun j => v j.1 * w j.2,
      fun j => M.mul_mem (hv j.1) (hw j.2),?_,fun i => ?_⟩
    · rw [plain_chain,hu,pow_succ]
    · rw [pow_succ,hf]
      exact (coupled_chain U U T T (fun j => v j i) (fun j => w j i)).symm

open Signal

def channel (w : X × Bool → I → ℂ) : Mark X → I → ℂ
  | none => 1
  | some p => w p

variable (G : Lattice X) (t u e : ℝ)

omit [Fintype I] in
theorem marked_step {h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (w : X × Bool → I → ℂ) (i : I) :
    paths (step G t u e h) (fun j => channel w j i) =
      1 + h • tilt G t u e (fun p => w p i) + (h*h) • cp (idle G t u e) := by
  have hp : paths (step G t u e h) (fun j => channel w j i) - plain (step G t u e h) =
      (h:ℂ) • ((u:ℂ)/2) • addField (fun p => w p i) := by
    simp only [paths,plain_eq,Fintype.sum_option,channel,Pi.one_apply,one_smul,
      add_sub_add_left_eq_sub,step,cp_scaled _ _ (by positivity : 0 ≤ h*u/2),
      addField,Finset.smul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    module
  rw [sub_eq_iff_eq_add.mp hp,plain_step G t u e hu hh,approx,tilt,smul_add,Complex.coe_smul]
  abel

omit [Fintype I] in
theorem marked_interval {τ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ τ)
    (hg : (generator G t u e).PosSemidef) {w : X × Bool → I → ℂ}
    (hw : ∀ p, w p ∈ M) :
    Safe M (fun i => Flow.U (tilt G t u e (fun p => w p i)) τ) 1 := by
  have hh (j : Mark X) : channel w j ∈ M := by
    cases j with
    | none => exact M.one_mem
    | some p => exact hw p
  let d (n : ℕ) := step G t u e (τ*(n:ℝ)⁻¹)
  refine Safe.mono (b:=1) (a:=‖Flow.U (-generator G t u e) τ‖) ?_ (contraction_time hg ht)
  refine Safe.limit (l:=atTop) (fun n : ℕ => (powers (d n) hh n).safe) ?_ ?_
  · refine tendsto_pi_nhds.mpr fun i => ?_
    let m (h : ℝ) := 1 + (τ*h) • tilt G t u e (fun p => w p i) +
      ((τ*h)*(τ*h)) • cp (idle G t u e)
    have hd := (hasDerivAt_id' (0:ℝ)).const_mul τ
    have he : HasDerivAt m (τ • tilt G t u e (fun p => w p i)) 0 := by
      simpa [m,Pi.add_def] using!
        (((hd.smul_const (tilt G t u e (fun p => w p i))).const_add 1).add
          ((hd.mul hd).smul_const (cp (idle G t u e))))
    apply (ProductLimit.product he (by simp [m])).congr
    intro n
    simp only [d,Pi.pow_apply,marked_step G t u e hu (by positivity : 0 ≤ τ*(n:ℝ)⁻¹),m]
  · simpa only [d,law,plain_history] using (law_limit G t u e hu ht).norm

end Branch
end Record
end Hubbard.Electron

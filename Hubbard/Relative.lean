module

public import Hubbard.Timed
public import Hubbard.CostFlow

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace
namespace Hubbard.Circuit
open Motion

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def rel (A D : B) (T t : ℝ) :=
  U A ((T:ℂ)-t) * U (A+D) t * U A (-(T:ℂ))

theorem rel_zero (A D : B) (T : ℝ) : rel A D T 0 = 1 := by
  simp [rel,U_zero,← U_add]

omit [CompleteSpace B] in
theorem rel_end (A D : B) (T : ℝ) :
    rel A D T T = U (A+D) T * U A (-(T:ℂ)) := by simp [rel,U_zero]

theorem rel_prod (A D : B) (T t : ℝ) :
    push [((T:ℂ)-t,A)] D * rel A D T t =
      U A ((T:ℂ)-t) * D * U (A+D) t * U A (-(T:ℂ)) := by
  rw [rel,push_eq]
  simp only [process,rewind,List.map_cons,List.map_nil,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.prod_cons,List.prod_nil,mul_one,← mul_assoc]
  rw [mul_assoc (U A _ * D),U_cancel,mul_one]

theorem real_deriv (A : B) (a : ℝ) :
    HasDerivAt (fun t : ℝ => U A t) (A * U A a) a := by
  have h := (Motion.deriv A a).scomp a (hasDerivAt_id' a).ofReal_comp
  rw [← (Flip.U_comm (Commute.refl A) a).eq]
  simpa only [Function.comp_def,Complex.ofReal_one,one_smul] using! h

theorem rel_deriv (A D : B) (T t : ℝ) :
    HasDerivAt (rel A D T) (push [((T:ℂ)-t,A)] D * rel A D T t) t := by
  have ha : HasDerivAt (fun a : ℝ => U A ((T:ℂ)-a)) (-(U A ((T:ℂ)-t)*A)) t := by
    simpa only [Function.comp_def,neg_smul,Complex.ofReal_one,one_smul] using!
      (Motion.deriv A ((T:ℂ)-t)).scomp t ((hasDerivAt_id' t).ofReal_comp.const_sub (T:ℂ))
  rw [rel_prod]
  convert (ha.mul (real_deriv (A+D) t)).mul_const (U A (-(T:ℂ))) using 1
  · rfl
  rw [neg_mul,add_mul A D,mul_add,← mul_assoc (U A ((T:ℂ)-t)) A,
    ← mul_assoc (U A ((T:ℂ)-t)) D,← add_assoc,neg_add_cancel,zero_add]

theorem pushed_deriv (W : Steps B) (A D : B) (T t : ℝ) :
    HasDerivAt (fun x => push W (rel A D T x))
      (push (W++[((T:ℂ)-t,A)]) D * push W (rel A D T t)) t := by
  rw [push_append,← push_mul]
  exact ((evalAt (actions W)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (rel_deriv A D T t)


open Flip
variable {S J : Type} [Fintype S] [Fintype J] [NormOneClass B]
  {P : J → (S → B) →L[ℂ] (S → B)} {d : ℕ} {T b : ℝ}

/-- Factor out a constant skew drift. The remaining cost is charged
only for the duration of the modified gate, including for a late gate. -/
theorem rel_cost (W : Steps (S → B)) (A D V : S → B)
    (hV : ∀ t : ℝ, Cost P d (U V t) 1)
    (hD : ∀ t ∈ Set.Icc 0 T, Cost P d (push (W++[((T:ℂ)-t,A)]) D - V) b)
    (hb : 0 ≤ b) (hT : 0 ≤ T) :
    Cost P d (push W (U (A+D) T * U A (-(T:ℂ)))) (Real.exp (2*b*T)) := by
  have hd (t) := pushed_deriv W A D T t
  rw [← rel_end]
  apply Cost.rotate (f:=fun t => push W (rel A D T t))
    (g:=fun t => push (W++[((T:ℂ)-t,A)]) D - V) _ _ hV hD hb hT
  · rw [rel_zero,push_eq,mul_one,process_rewind]
  intro t
  rw [add_sub_cancel]
  exact hd t

end Hubbard.Circuit

module

public import Hubbard.Levels

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace
namespace Hubbard.Circuit
open Motion

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def pair (A V : B) := L A - Motion.R V

omit [CompleteSpace B] in
theorem pair_apply (A V X : B) : pair A V X = A * X - X * V := rfl

theorem pair_exp (A V X : B) (z : ℂ) :
    U (pair A V) z X = U A z * X * U V (-z) := by
  let +nondep : NormedAlgebra ℚ (B →L[ℂ] B) := .restrictScalars ℚ ℝ _
  have hp : z • pair A V = L (z • A) + Motion.R ((-z) • V) := by
    ext Y
    change z • (A*Y-Y*V) = (z • A)*Y + Y*((-z) • V)
    rw [smul_sub,smul_mul_assoc,mul_smul_comm,neg_smul,sub_eq_add_neg]
  have he : Commute (L (z • A)) (Motion.R ((-z) • V)) :=
    ContinuousLinearMap.ext fun Y => (mul_assoc _ _ _).symm
  rw [U,hp,exp_add_of_commute he,mul_apply_eq_comp,exp_L,exp_R,U,U,mul_assoc]

def line (P : List (B × B)) (z : ℂ) : B := (P.map fun p => U p.1 z).prod

def advance (P : List (B × B)) (z : ℂ) (X : B) :=
  run (P.map fun p => pair p.1 p.2) z X

theorem place (P : List (B × B)) (z : ℂ) (X : B) :
    advance P z X * (P.map fun p => U p.2 z).prod = line P z * X := by
  induction P with
  | nil => simp [advance,run,line]
  | cons p P ih =>
    simp only [advance,run,line,List.map_cons,List.prod_cons,mul_apply_eq_comp,pair_exp] at ih ⊢
    rw [mul_assoc (U p.1 z * _),← mul_assoc (U p.2 (-z)),U_cancel,one_mul,
      mul_assoc,ih,mul_assoc]

omit [CompleteSpace B] in
theorem split (P Q : List (B × B)) (z : ℂ) (X : B) :
    advance (P++Q) z X = advance P z (advance Q z X) := by
  simp only [advance,run,List.map_append,List.prod_append,mul_apply_eq_comp]

theorem line_constant (m : ℕ) (A : B) (z : ℂ) :
    line (List.replicate m (A,A)) z = U A (m*z) := by
  induction m with
  | zero => simp [line,U_zero]
  | succ m ih =>
    rw [List.replicate_succ,line,List.map_cons,List.prod_cons,← line,ih,Nat.cast_succ,
      add_mul,one_mul,add_comm,U_add]

theorem advance_constant (m : ℕ) (A X : B) (z : ℂ) :
    advance (List.replicate m (A,A)) z X = U A (m*z) * X * U A (-(m*z)) := by
  induction m with
  | zero => simp [advance,run,U_zero]
  | succ m ih =>
    rw [List.replicate_succ,show ∀ (a : B × B) l,
        advance (a::l) z X = U a.1 z * advance l z X * U a.2 (-z) by
          intros
          simp only [advance,run,List.map_cons,List.prod_cons,mul_apply_eq_comp,pair_exp],
      ih,Nat.cast_succ,add_mul,one_mul,add_comm,neg_add_rev,U_add,U_add]
    simp only [mul_assoc]

variable {S : Type} [Fintype S]
theorem U_point (f : S → B) (z : ℂ) (s : S) : U f z s = U (f s) z := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (S → B) := .restrictScalars ℚ ℂ _
  exact map_exp (Pi.evalRingHom (fun _ : S => B) s) (continuous_apply s) (z • f)

omit [CompleteSpace B] [NormedAlgebra ℂ B] [Fintype S] in
theorem point_prod (l : List (S → B)) (s : S) :
    l.prod s = (l.map fun x => x s).prod := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.prod_cons,Pi.mul_apply,List.map_cons,List.prod_cons,ih]

end Hubbard.Circuit

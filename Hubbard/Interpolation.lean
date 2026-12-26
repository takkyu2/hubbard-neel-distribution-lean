module

public import Hubbard.Cube
public import Hubbard.Barrier
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

theorem deriv_left (T : B) (z : ℂ) :
    HasDerivAt (fun q : ℂ => U T (1-q)) (-(U T (1-z)*T)) z := by
  simpa only [Function.comp_def,neg_smul,one_smul] using!
    (Motion.deriv T (1-z)).scomp z ((hasDerivAt_id' z).const_sub 1)

def regular (P : (S → B) →L[ℂ] (S → B)) : Prop :=
  ∀ (f : S → B) (x : B), P (fun s => f s * x) = fun s => P f s * x

def Residual (P : (S → B) →L[ℂ] (S → B)) (A D : S → B) (C : B) : Prop :=
  ∀ s, A s*C-P A s = D s*A s

def op (P : (S → B) →L[ℂ] (S → B)) (D : S → B) (z : ℂ) (f : S → B) : S → B :=
  U P z (D * U P (-z) f)

def terminal (A : S → B) (C : B) (z : ℂ) (s : S) := A s * U C z

def evolve (P : (S → B) →L[ℂ] (S → B)) (A : S → B) (C : B) (z : ℂ) : S → B :=
  U P (1-z) (terminal A C z)

variable {P : (S → B) →L[ℂ] (S → B)} {A D : S → B} {C : B}

omit [CompleteSpace B] [Fintype S] in
theorem regular_source [CommMonoid S] {I : Type} [Fintype I] (a : I → ℝ) (k : I → S) :
    regular (source B a k) := by
  intro f x
  funext s
  simp only [source_apply,Finset.sum_mul,smul_mul_assoc]

omit [Fintype S] in
theorem kick (A : S → B) (C : B) (z : ℂ) :
    HasDerivAt (terminal A C) (fun s => A s * (C * U C z)) z :=
  hasDerivAt_pi.mpr fun s => (hasDerivAt_exp_smul_const' C z).const_mul (A s)

theorem evol_deriv (hp : regular P) (hd : Residual P A D C) (z : ℂ) :
    HasDerivAt (evolve P A C) (op P D (1-z) (evolve P A C z)) z := by
  have hh := (deriv_left P z).clm_apply (kick A C z)
  have hu : U P (-(1-z)) (U P (1-z) (terminal A C z)) = terminal A C z := by
    rw [← mul_apply_eq_comp,U_cancel,one_apply_eq_self]
  have hk : ∀ q, (fun s => A s * (C * U C q)) - P (terminal A C q) = D * terminal A C q := by
    intro q
    unfold terminal
    rw [hp]
    funext s
    simp only [Pi.sub_apply,Pi.mul_apply,← mul_assoc,← sub_mul,hd s]
  rw [neg_apply,mul_apply_eq_comp,add_comm,← sub_eq_add_neg,← map_sub,hk] at hh
  unfold op evolve
  rw [hu]
  exact hh

/-- Weighted row estimates of the defect after moving the remaining
phase to the left. -/
def Controls (P : (S → B) →L[ℂ] (S → B)) (D : S → B) (w : S → ℝ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ t ∈ Icc (0:ℝ) 1, ∀ f : S → B,
    (∀ s, ‖f s‖ ≤ K*Real.exp (w s*t)) → ∀ s,
      ‖op P D (1-(t:ℂ)) f s‖ ≤ K*Real.exp (w s*t)*w s

theorem interpolate {w : S → ℝ} (hp : regular P) (hd : Residual P A D C)
    (h0 : ∀ s, ‖U P 1 A s‖ ≤ 1) (hc : Controls P D w) (s : S) :
    ‖A s * exp C‖ ≤ Real.exp (w s) := by
  have hder (t : ℝ) :
      HasDerivAt (fun a : ℝ => evolve P A C a)
        (op P D (1-(t:ℂ)) (evolve P A C t)) t := by
    simpa only [Function.comp_def,Complex.ofReal_one,one_smul] using!
      (evol_deriv hp hd t).scomp t (hasDerivAt_id' t).ofReal_comp
  have he0 (r : S) : ‖evolve P A C (↑(0:ℝ)) r‖ ≤ 1 := by
    rw [evolve,Complex.ofReal_zero,sub_zero,show terminal A C 0 = A by funext; simp [terminal,U_zero]]
    exact h0 r
  have hq := Barrier.fence (w:=w) he0
    (fun t i => hasDerivAt_pi.mp (hder t) i)
    (fun K hk t ht => hc K hk t ht _) 1 (right_mem_Icc.mpr zero_le_one) s
  rw [show exp C = U C 1 by simp [U]]
  simpa only [evolve,Complex.ofReal_one,sub_self,U_zero,one_apply_eq_self,terminal,mul_one] using hq

end Hubbard.Flip

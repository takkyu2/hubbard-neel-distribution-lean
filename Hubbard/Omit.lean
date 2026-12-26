module

public import Hubbard.Remove
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]



variable {P Q : (S → B) →L[ℂ] (S → B)} {A D : S → B} {C E : B}
  {J : Type}

theorem regular.U_map (hp : regular P) (z : ℂ) : regular (U P z) := by
  intro f x
  have h : Commute P (Motion.R (fun _ : S => x)) :=
    ContinuousLinearMap.ext fun g => hp g x
  exact DFunLike.congr_fun (U_comm (x:=P) (y:=Motion.R (fun _ : S => x)) h z).eq f

omit [CompleteSpace B] [Fintype S] in
theorem regular.sum (p : J → (S → B) →L[ℂ] (S → B)) (I : Finset J)
    (h : ∀ j ∈ I, regular (p j)) : regular (∑ j ∈ I, p j) := by
  intro f x
  funext s
  simp only [sum_apply,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j hj => congrFun (h j hj f x) s)

def keep (B : Type) [Zero B] [One B] (p : S → Prop) (s : S) : B := if p s then 1 else 0

/-- The complement source never shifts a coordinate in this label. -/
theorem open_eq {p : S → Prop} (hq : leaves Q (keep B p)) (z : ℂ)
    {f g : S → B} (h : ∀ s, p s → f s = g s) {s : S} (hs : p s) :
    U Q z f s = U Q z g s := by
  have he : keep B p * f = keep B p * g := by
    funext i
    by_cases hi : p i
    · simp [keep, hi,h i hi]
    · simp [keep, hi]
  have hu := congrArg (fun a => U Q z a) he
  rw [leaves_U hq z,leaves_U hq z] at hu
  simpa [keep,hs] using congrFun hu s

def change (P : (S → B) →L[ℂ] (S → B)) (C : B) (f : S → B) : S → B :=
  (fun s => f s * C) - P f

theorem change_U (hq : regular Q) (h : Commute P Q) (z : ℂ) (f : S → B) :
    change P C (U Q z f) = U Q z (change P C f) := by
  unfold change
  rw [map_sub,regular.U_map hq z,← mul_apply_eq_comp,← (U_comm (x:=Q) (y:=P) h.symm z).eq,mul_apply_eq_comp]

theorem change_open {p : S → Prop} (hq : leaves Q (keep B p)) (hr : regular Q)
    (hp : regular P) (h : Commute P Q)
    (hd : ∀ s, p s → A s*C-P A s = D s*A s) (hc : Commute E C)
    (z t : ℂ) {s : S} (hs : p s) :
    change P C (U Q z (terminal A E t)) s = op Q D z (U Q z (terminal A E t)) s := by
  rw [change_U hr h,op,← mul_apply_eq_comp,U_cancel,one_apply_eq_self]
  refine open_eq hq z ?_ hs
  intro i hi
  unfold change terminal
  rw [hp]
  simp only [Pi.sub_apply,Pi.mul_apply,mul_assoc,(U_comm hc t).eq]
  rw [← mul_assoc,← sub_mul,hd i hi,mul_assoc]


theorem flow_deriv (hp : regular P) (A : S → B) (C : B) (z : ℂ) :
    HasDerivAt (evolve P A C) (change P C (evolve P A C z)) z := by
  have hh := (deriv_left P z).clm_apply (kick A C z)
  rw [neg_apply,mul_apply_eq_comp,add_comm,← sub_eq_add_neg,← map_sub] at hh
  unfold evolve
  rw [change_U hp (Commute.refl P)]
  have hk : (fun s => A s * (C * U C z)) - P (terminal A C z) =
      change P C (terminal A C z) := by
    unfold change terminal
    simp only [mul_assoc,(U_comm (Commute.refl C) z).eq]
  rw [hk] at hh
  exact hh

omit [CompleteSpace B] [Fintype S] in
theorem change_sum [Fintype J] (p : J → (S → B) →L[ℂ] (S → B)) (c : J → B)
    (f : S → B) (s : S) :
    change (∑ j, p j) (∑ j, c j) f s = ∑ j, change (p j) (c j) f s := by
  simp only [change,Pi.sub_apply,Finset.mul_sum,sum_apply,Finset.sum_apply,Finset.sum_sub_distrib]

omit [CompleteSpace B] [Fintype S] in
theorem change_sub (P : (S → B) →L[ℂ] (S → B)) (C : B) (f g : S → B) :
    change P C (f-g) = change P C f - change P C g := by
  funext s
  simp only [change,Pi.sub_apply,map_sub,sub_mul]
  abel

variable {f : S → B} {v : S → ℝ} {K r : ℝ}

omit [CompleteSpace B] [Fintype S] in
theorem change_bound (hp : Rate v P r) (hc : ‖C‖ ≤ r) (hk : 0 ≤ K) (hf : Fits v f K)
    (s : S) : ‖change P C f s‖ ≤ K * Real.exp (v s) * (2*r) := by
  rw [change,Pi.sub_apply]
  have ha := (norm_mul_le (f s) C).trans (mul_le_mul (hf s) hc (norm_nonneg _) (by positivity))
  exact (norm_sub_le ..).trans ((add_le_add ha (hp hk hf s)).trans_eq (by ring))

theorem small_exp (hr : 0 ≤ r) (hr' : r ≤ 1) : Real.exp r - 1 ≤ 3*r := by
  have ha := Real.add_one_le_exp (-r)
  rw [Real.exp_neg,← one_div] at ha
  have hb := (le_div_iff₀ (Real.exp_pos _)).mp ha
  have hd := (Real.exp_le_exp.mpr hr').trans Real.exp_one_lt_d9.le
  linarith only [hb,mul_le_mul_of_nonneg_left hd hr,hr]

/-- The rows used in the derivative can omit the label's own phase.
Removing a small source costs only a second order error. -/
theorem change_bound_open {p : S → Prop} (hq : leaves Q (keep B p)) (hu : regular Q)
    (hp : regular P) (h : Commute P Q)
    (hd : ∀ s, p s → A s*C-P A s = D s*A s) (hc : Commute E C)
    {z t : ℂ} (hz : ‖z‖ ≤ 1) {s : S} (hs : p s)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (ha : Rate v P r) (hb : ‖C‖ ≤ r)
    (hk : 0 ≤ K) (hf : Fits v (U (P+Q) z (terminal A E t)) K)
    {q : ℝ} (hn : 0 ≤ q)
    (row : ∀ ⦃g : S → B⦄ ⦃M : ℝ⦄, 0 ≤ M → Fits v g M →
      ‖op Q D z g s‖ ≤ M * Real.exp (v s) * q) :
    ‖change P C (U (P+Q) z (terminal A E t)) s‖ ≤
      K * Real.exp (v s) * (3*q + 6*r^2) := by
  let g := U (P+Q) z (terminal A E t)
  let b := U Q z (terminal A E t)
  have he : U P (-z) g = b := by
    unfold g b
    rw [U_split h,mul_apply_eq_comp,← mul_apply_eq_comp,U_cancel,one_apply_eq_self]
  have hh : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hg : Fits v b (K*Real.exp r) := he ▸ ha.U_bound hr hf hk hh
  have hdlt : Fits v (b-g) (K*(Real.exp r-1)) := by
    rw [← he]
    exact ha.U_delta hr hf hk hh
  have h1 : ‖change P C b s‖ ≤ K * Real.exp r * Real.exp (v s) * q := by
    unfold b
    rw [change_open hq hu hp h hd hc _ _ hs]
    exact row (by positivity) hg
  have h2 := change_bound ha hb (show 0 ≤ K*(Real.exp r-1) by
    have := Real.add_one_le_exp r
    exact mul_nonneg hk (by linarith)) hdlt s
  rw [change_sub,Pi.sub_apply,norm_sub_rev] at h2
  refine (norm_le_norm_sub_add (change P C g s) (change P C b s)).trans
    ((add_le_add h2 h1).trans ?_)
  have h3 : Real.exp r ≤ 3 := (Real.exp_le_exp.mpr hr').trans (by linarith [Real.exp_one_lt_d9])
  have h4 := small_exp hr hr'
  calc
    _ ≤ K * (3*r) * Real.exp (v s) * (2*r) + K * 3 * Real.exp (v s) * q := by gcongr
    _ = _ := by ring

end Hubbard.Flip

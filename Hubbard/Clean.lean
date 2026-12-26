module

public import Hubbard.Omit

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]



variable {J : Type} [Fintype J]
  {P : J → (S → B) →L[ℂ] (S → B)} {A : S → B} {D : J → S → B} {C : J → B}

def exceptOne (P : J → (S → B) →L[ℂ] (S → B)) (j : J) :=
  ∑ i ∈ Finset.univ.erase j, P i

omit [CompleteSpace B] [Fintype S] in
theorem exceptOne_eq (P : J → (S → B) →L[ℂ] (S → B)) (j : J) :
    ∑ i, P i = P j + exceptOne P j :=
  (Finset.add_sum_erase _ P (Finset.mem_univ j)).symm

variable {w : S → ℝ} {p : J → S → Prop} {q : J → S → ℝ} {r : ℝ}

structure OpenControl (P : J → (S → B) →L[ℂ] (S → B)) (A : S → B)
    (D : J → S → B) (C : J → B) (p : J → S → Prop) (w : S → ℝ)
    (q : J → S → ℝ) (r : ℝ) : Prop where
  reg : ∀ j, regular (P j)
  shifts : ∀ i j, Commute (P i) (P j)
  kicks : ∀ i j, Commute (C i) (C j)
  avoid : ∀ j, leaves (exceptOne P j) (keep B (p j))
  error : ∀ j s, p j s → A s*C j-P j A s = D j s*A s
  small : r ∈ Icc (0:ℝ) 1
  bound : ∀ j, ‖C j‖ ≤ r
  rate : ∀ j, ∀ t ∈ Icc (0:ℝ) 1, Rate (fun s => w s*t) (P j) r
  nonneg : ∀ j s, p j s → 0 ≤ q j s
  row : ∀ j s, p j s → ∀ t ∈ Icc (0:ℝ) 1, ∀ ⦃g : S → B⦄ ⦃K : ℝ⦄, 0 ≤ K →
    Fits (fun s => w s*t) g K →
    ‖op (exceptOne P j) (D j) (1-(t:ℂ)) g s‖ ≤ K * Real.exp (w s*t) * q j s
  budget : ∀ s, (∑ j, if p j s then 3*q j s + 6*r^2 else 2*r) ≤ w s

theorem OpenControl.bound_change (h : OpenControl P A D C p w q r)
    (j : J) (s : S) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {K : ℝ} (hk : 0 ≤ K)
    (hf : Fits (fun a => w a*t) (evolve (∑ i, P i) A (∑ i, C i) t) K) :
    ‖change (P j) (C j) (evolve (∑ i, P i) A (∑ i, C i) t) s‖ ≤
      K * Real.exp (w s*t) * (if p j s then 3*q j s + 6*r^2 else 2*r) := by
  split
  · rename_i hs
    have hq : regular (exceptOne P j) := regular.sum P _ (fun i _ => h.reg i)
    have hc : Commute (P j) (exceptOne P j) := Commute.sum_right _ P _ (fun i _ => h.shifts j i)
    have he : Commute (∑ i, C i) (C j) := Commute.sum_left _ C _ (fun i _ => h.kicks i j)
    have hz : ‖1-(t:ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact sub_le_self _ ht.1
    unfold evolve at *
    rw [exceptOne_eq P j] at hf ⊢
    exact change_bound_open (h.avoid j) hq (h.reg j) hc (h.error j) he hz hs h.small.1
      h.small.2 (h.rate j t ht) (h.bound j) hk hf (h.nonneg j s hs) (h.row j s hs t ht)
  · exact change_bound (h.rate j t ht) (h.bound j) hk hf s


theorem OpenControl.interpolate (h : OpenControl P A D C p w q r)
    (h0 : ∀ s, ‖U (∑ i, P i) 1 A s‖ ≤ 1) (s : S) :
    ‖A s * exp (∑ i, C i)‖ ≤ Real.exp (w s) := by
  let T := ∑ i, P i
  let E := ∑ i, C i
  have hp : regular T := regular.sum P _ (fun i _ => h.reg i)
  have hder (t : ℝ) :
      HasDerivAt (fun a : ℝ => evolve T A E a) (change T E (evolve T A E t)) t := by
    simpa only [Function.comp_def,Complex.ofReal_one,one_smul] using!
      (flow_deriv hp A E t).scomp t (hasDerivAt_id' t).ofReal_comp
  have he0 (a : S) : ‖evolve T A E (↑(0:ℝ)) a‖ ≤ 1 := by
    rw [evolve,Complex.ofReal_zero,sub_zero,show terminal A E 0 = A by funext; simp [terminal,U_zero]]
    exact h0 a
  have hb (K : ℝ) (hk : 0 ≤ K) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (hf : Fits (fun a => w a*t) (evolve T A E t) K) (a : S) :
      ‖change T E (evolve T A E t) a‖ ≤ K*Real.exp (w a*t)*w a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.budget a) (by positivity))
    rw [Finset.mul_sum,change_sum]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => h.bound_change j a ht hk hf)
  have hq := Barrier.fence (w:=w) he0
    (fun t i => hasDerivAt_pi.mp (hder t) i) hb 1 (right_mem_Icc.mpr zero_le_one) s
  rw [show exp (∑ i, C i) = U E 1 by simp [E,U]]
  simpa only [evolve,Complex.ofReal_one,sub_self,U_zero,one_apply_eq_self,terminal,mul_one] using hq

end Hubbard.Flip

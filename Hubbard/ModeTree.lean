module

public import Hubbard.SolveMode

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Set
namespace Hubbard.ChargeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d T r P ε : ℝ}


variable [CompleteSpace E]


structure Tree (I : Type*) where
  mode : I → ℝ
  gap : ∀ i, 1/2 ≤ |mode i|
  children : I → Finset I
  degree : I → ℕ
  step : ∀ i, ∀ j ∈ children i, degree j = degree i + 1
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i

namespace Tree

variable {I : Type*} (D : Tree I)

def Cost (q : ℕ) (P : ℝ) := ∀ i, D.degree i < q →
  ∑ j ∈ D.children i, D.weight j ≤ P * D.weight i

def coupling (r : ℝ) (f : I → ℝ → E) (i : I) (t : ℝ) : E :=
  (-r) • (∑ j ∈ D.children i, f j t)

def predict (T r : ℝ) (v : I → E) : ℕ → I → ℝ → E
  | 0, _ => fun _ => 0
  | n+1, i =>
    if D.mode i < 0 then solve (D.mode i) 0 0 (D.coupling r (predict T r v n) i)
    else solve (D.mode i) T (v i) (D.coupling r (predict T r v n) i)

variable {D} {v : I → E} {n q : ℕ} {i : I}

omit [CompleteSpace E] in
theorem left (h : D.mode i < 0) :
    D.predict T r v (n+1) i 0 = 0 := by rw [predict,ite_eq_left h,solve_at]

omit [CompleteSpace E] in
theorem right (h : 0 ≤ D.mode i) :
    D.predict T r v (n+1) i T = v i := by rw [predict,ite_eq_right (not_lt.mpr h),solve_at]

theorem derivative (D : Tree I) (T r : ℝ) (v : I → E) (n : ℕ) (i : I) (t : ℝ) :
    HasDerivAt (D.predict T r v (n+1) i)
      (D.mode i • D.predict T r v (n+1) i t + D.coupling r (D.predict T r v n) i t) t := by
  induction n generalizing i t with
  | zero =>
    have hc : Continuous (D.coupling r (D.predict T r v 0) i) := by unfold coupling;simp [predict];exact continuous_const
    rw [predict];split <;> exact solve_deriv _ _ _ hc t
  | succ n ih =>
    have hp (j : I) : Continuous (D.predict T r v (n+1) j) :=
      continuous_iff_continuousAt.mpr (fun s => (ih j s).continuousAt)
    have hc : Continuous (D.coupling r (D.predict T r v (n+1)) i) := by unfold coupling;fun_prop
    rw [predict];split <;> exact solve_deriv _ _ _ hc t

variable {f g : I → ℝ → E}

omit [CompleteSpace E] in
theorem coupling_bound (h : D.Cost q P) (hi : D.degree i < q)
    {t R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ j ∈ D.children i, ‖f j t‖ ≤ D.weight j * R) :
    ‖D.coupling r f i t‖ ≤ |r| * P * D.weight i * R := by
  rw [coupling,norm_smul,Real.norm_eq_abs,abs_neg,mul_assoc |r| P,mul_assoc |r|]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (abs_nonneg _)
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) hR

omit [CompleteSpace E] in
theorem coupling_diff (h : D.Cost q P) (hi : D.degree i < q)
    {t R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ j ∈ D.children i, ‖f j t - g j t‖ ≤ D.weight j * R) :
    ‖D.coupling r f i t - D.coupling r g i t‖ ≤ |r| * P * D.weight i * R := by
  rw [coupling,coupling,← smul_sub,← Finset.sum_sub_distrib]
  exact coupling_bound (f:=fun j s => f j s - g j s) h hi hR hf

/- The response at every order uses only the upper end of modes of positive sign. -/
omit [CompleteSpace E] in
theorem predict_agree {v' : I → E} (h : ∀ j, 0 ≤ D.mode j → v j = v' j) :
    D.predict T r v n = D.predict T r v' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [predict,predict,ih]
    split
    · rfl
    · rename_i hi;rw [h i (le_of_not_gt hi)]

theorem predict_bound (h : D.Cost q P) (hr : |r| * P ≤ 1/4)
    (hv : ∀ j, D.degree j ≤ q → 0 ≤ D.mode j → ‖v j‖ ≤ D.weight j)
    (hi : D.degree i + n ≤ q) : ∀ t ∈ Icc 0 T, ‖D.predict T r v n i t‖ ≤ D.weight i := by
  induction n generalizing i with
  | zero => simp only [predict,norm_zero];exact fun _ _ => D.nonneg i
  | succ n ih =>
    have he : ∀ t, cap 0 (D.weight i) t = D.weight i := by simp [cap]
    refine fun t h₁ => (enclose (D.gap i) (le_refl 0) (D.nonneg i)
      (fun s _ => D.derivative T r v n i s) ?_ ?_ ?_ t h₁).trans_eq (he _)
    · intro hh;rw [left hh,he,norm_zero];exact D.nonneg i
    · intro hh;rw [right hh,he];exact hv i (by omega) hh
    intro s hs
    rw [he]
    have hb := coupling_bound (r:=r) (f:=D.predict T r v n) h
      (i:=i) (t:=s) (by omega) zero_le_one fun j hj => by
        rw [mul_one];exact ih (by rw [D.step i j hj];omega) s hs
    exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hr (D.nonneg i)])

end Tree
end Hubbard.ChargeFlow

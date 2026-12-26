module

public import Hubbard.ModeTree

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Set
namespace Hubbard.ChargeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d T r P ε : ℝ}


variable [CompleteSpace E]



namespace Tree
variable {I : Type*} {D : Tree I} {n q : ℕ} {i : I}
    {f g : I → ℝ → E}

structure Runs (D : Tree I) (T r ε : ℝ) (q : ℕ) (f g : I → ℝ → E) : Prop where
  bounded : ∀ i, D.degree i ≤ q → ∀ t ∈ Icc 0 T, ‖f i t‖ ≤ D.weight i
  source : ∀ i, D.degree i < q → ∀ t ∈ Icc 0 T, ‖g i t‖ ≤ D.weight i * ε
  evol : ∀ i, D.degree i < q → ∀ t ∈ Icc 0 T,
    HasDerivAt (f i) (D.mode i • f i t + (D.coupling r f i t + g i t)) t

def err (P r ε : ℝ) (n : ℕ) := (4*(|r| * P))^n + 8*ε

theorem err_nonneg (hp : 0 ≤ P) (hε : 0 ≤ ε) : 0 ≤ err P r ε n := by
  unfold err;positivity

theorem inherit {U : ℝ} (hr : |r| * P ≤ 1/8) (hε : 0 ≤ ε) (hU : 0 ≤ U) (t : ℝ) :
    |r| * P*U*(Real.exp (-t/4)+err P r ε n) + U*ε ≤
      cap U (U*err P r ε (n+1)) t/4 := by
  unfold cap err
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hU (Real.exp_pos (-t/4)).le),
    mul_le_mul_of_nonneg_right hr (mul_nonneg hU hε),mul_nonneg hU (Real.exp_pos (-t/4)).le]

theorem Runs.estimate (h : D.Runs T r ε q f g) (hc : D.Cost q P)
    (hp : 0 ≤ P) (hε : 0 ≤ ε) (hr : |r| * P ≤ 1/8) (hi : D.degree i + n ≤ q) :
    ∀ t ∈ Icc 0 T, ‖f i t - D.predict T r (fun j => f j T) n i t‖ ≤
      D.weight i * (Real.exp (-t/4) + err P r ε n) := by
  let v (j) := f j T
  induction n generalizing i with
  | zero =>
    intro t ht
    rw [predict,sub_zero]
    apply (h.bounded i hi t ht).trans
    apply le_mul_of_one_le_right (D.nonneg i)
    rw [err,pow_zero]
    linarith [Real.exp_pos (-t/4)]
  | succ n ih =>
    let R (k) := D.weight i * err P r ε k
    have hR (k) : 0 ≤ R k := mul_nonneg (D.nonneg i) (err_nonneg hp hε)
    let L (t) := D.coupling r f i t - D.coupling r (D.predict T r v n) i t + g i t
    let Y (t) := f i t - D.predict T r v (n+1) i t
    have hd (t) (ht : t ∈ Icc 0 T) :
        HasDerivAt Y (D.mode i • Y t + L t) t := by
      convert (h.evol i (by omega) t ht).sub (D.derivative T r v n i t) using 1
      unfold Y L
      rw [smul_sub]
      abel
    intro t ht
    refine (enclose (D.gap i) (D.nonneg i) (hR (n+1)) hd ?_ ?_ ?_ t ht).trans_eq ?_
    · intro hneg
      rw [show Y 0 = f i 0 by unfold Y;rw [left hneg,sub_zero],cap,neg_zero,zero_div,Real.exp_zero,mul_one]
      exact (h.bounded i (by omega) 0 ⟨le_rfl,ht.1.trans ht.2⟩).trans
        (le_add_of_nonneg_right (hR _))
    · intro hpos
      have he : Y T = 0 := by unfold Y;rw [right hpos];exact sub_self _
      rw [he,norm_zero]
      exact cap_nonneg (D.nonneg _) (hR _) _
    · intro s hs
      have hb := coupling_diff (f:=f) (g:=D.predict T r v n) (t:=s) (r:=r) (i:=i)
        hc (by omega) (add_nonneg (Real.exp_pos (-s/4)).le (err_nonneg (n:=n) (r:=r) hp hε))
        (fun j hj => ih (by rw [D.step i j hj];omega) s hs)
      exact (norm_add_le ..).trans ((add_le_add hb (h.source i (by omega) s hs)).trans
        (inherit hr hε (D.nonneg i) s))
    · exact (mul_add ..).symm

theorem negative_bound {v : I → E}
    (h : D.Cost q P) (hp : 0 ≤ P) (hr : |r| * P ≤ 1/4)
    (hv : ∀ j, D.degree j ≤ q → 0 ≤ D.mode j → ‖v j‖ ≤ D.weight j)
    (hi : D.degree i + n ≤ q) (hd : D.mode i < 0) :
    ∀ t ∈ Icc 0 T, ‖D.predict T r v n i t‖ ≤ 4*(|r| * P)*D.weight i := by
  have hc : 0 ≤ 4*(|r| * P)*D.weight i :=
    mul_nonneg (by positivity) (D.nonneg _)
  cases n with
  | zero => exact fun t _ => (norm_zero.trans_le hc)
  | succ n =>
    have he (t) : cap 0 (4*(|r| * P)*D.weight i) t = 4*(|r| * P)*D.weight i := by simp [cap]
    intro t ht
    refine (enclose (D.gap i) (le_refl 0) hc (fun s _ => D.derivative T r v n i s)
      ?_ ?_ ?_ t ht).trans_eq (he _)
    · intro hneg;rw [left hneg,norm_zero,he];exact hc
    · intro hpos;exact False.elim (not_lt.mpr hpos hd)
    intro s hs
    rw [he]
    refine (coupling_bound (r:=r) (f:=D.predict T r v n) h (i:=i) (t:=s)
      (by omega) zero_le_one ?_).trans_eq (by ring)
    intro j hj
    rw [mul_one]
    exact predict_bound h hr hv (by rw [D.step i j hj];omega) s hs

end Tree
end Hubbard.ChargeFlow

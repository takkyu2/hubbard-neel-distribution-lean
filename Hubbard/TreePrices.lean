module

public import Hubbard.ReplaceMode

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Set
namespace Hubbard.ChargeFlow.Tree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T r P R : ℝ} {I : Type*} {D : Tree I} {v : I → E} {n m q : ℕ} {i : I}



theorem price_region (h : D.Cost q P) (hr : |r| * P ≤ 1/4) (hR : 0 ≤ R)
    (hv : ∀ j, D.degree i ≤ D.degree j → D.degree j < D.degree i+n →
      0 ≤ D.mode j → ‖v j‖ ≤ D.weight j * R)
    (hi : D.degree i+n ≤ q) :
    ∀ t ∈ Icc 0 T, ‖D.predict T r v n i t‖ ≤ D.weight i * R := by
  induction n generalizing i with
  | zero =>
    intro t _
    rw [predict,norm_zero];exact mul_nonneg (D.nonneg i) hR
  | succ n ih =>
    have he : ∀ t, cap 0 (D.weight i * R) t = D.weight i * R := by simp [cap]
    have hw := mul_nonneg (D.nonneg i) hR
    refine fun t ht => (enclose (D.gap i) (le_refl 0) hw
      (fun s _ => D.derivative T r v n i s) ?_ ?_ ?_ t ht).trans_eq (he _)
    · intro hh;rw [left hh,he,norm_zero];exact hw
    · intro hh;rw [right hh,he];exact hv i le_rfl (by omega) hh
    intro s hs
    rw [he]
    refine (coupling_bound (f:=D.predict T r v n) (t:=s) (i:=i) h (by omega) hR ?_).trans ?_
    · intro j hj
      have := D.step i j hj
      exact ih (i:=j) (fun k hl hu => hv k (by omega) (by omega)) (by omega) s hs
    linarith only [mul_le_mul_of_nonneg_right hr hw]



/-- Estimate only the generations that differ between two truncations.
No bound on v at any lower generation is used. -/
theorem price_tail (h : D.Cost q P) (hp : 0 ≤ P) (hr : |r| * P ≤ 1/4) (hR : 0 ≤ R)
    (hm : m ≤ n) (hi : D.degree i+n ≤ q)
    (hv : ∀ j, D.degree i+m ≤ D.degree j → D.degree j < D.degree i+n →
      0 ≤ D.mode j → ‖v j‖ ≤ D.weight j * R) :
    ∀ t ∈ Icc 0 T, ‖D.predict T r v n i t - D.predict T r v m i t‖ ≤
      D.weight i * ((4*(|r| * P))^m * R) := by
  induction m generalizing i n with
  | zero =>
    simp only [predict,sub_zero,pow_zero,one_mul]
    exact price_region h hr hR hv hi
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      let F (t : ℝ) := D.predict T r v (n+1) i t - D.predict T r v (m+1) i t
      let g (t : ℝ) := D.coupling r (D.predict T r v n) i t -
        D.coupling r (D.predict T r v m) i t
      have hd (t : ℝ) (_ : t ∈ Icc 0 T) : HasDerivAt F (D.mode i • F t + g t) t := by
        convert (D.derivative T r v n i t).sub (D.derivative T r v m i t) using 1
        unfold F g
        rw [smul_sub]
        abel
      have hw := mul_nonneg (D.nonneg i)
        (show 0 ≤ (4*(|r| * P))^(m+1) * R by positivity)
      refine fun t ht => (enclose (D.gap i) (le_refl 0) hw hd ?_ ?_ ?_ t ht).trans_eq (by simp [cap])
      · intro hh;simpa only [F,left hh,sub_self,norm_zero,cap,zero_mul,zero_add] using hw
      · intro hh;simpa only [F,right hh,sub_self,norm_zero,cap,zero_mul,zero_add] using hw
      intro s hs
      simp only [cap,zero_mul,zero_add]
      refine (coupling_diff (f:=D.predict T r v n) (g:=D.predict T r v m)
        (i:=i) (t:=s) h (by omega) (show 0 ≤ (4*(|r| * P))^m * R by positivity) ?_).trans_eq
        (by rw [pow_succ];ring)
      intro j hj
      have := D.step i j hj
      exact ih (i:=j) (n:=n) (by omega) (by omega)
        (fun k hl hu => hv k (by omega) (by omega)) s hs


end Hubbard.ChargeFlow.Tree

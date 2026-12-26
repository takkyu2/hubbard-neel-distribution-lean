module

public import Hubbard.CrossRoutes

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {f g : D → ℂ} {A B : ℝ}
variable {ι κ : Type} {S : Scope X D} {C : D → Prop}
  {i l : ι} {j k K : ℕ} {c ε ρ a u e : ℝ} {T : Finset ι}
variable [DecidableEq ι] [DecidableEq κ] {P : Panel ι D} {Q : Panel κ D} {b : κ}

theorem mean_norm {n : ℕ} (hn : 0 < n) {f : ℕ → ℂ} {A : ℝ}
    (h : ∀ i ∈ range n, ‖f i‖ ≤ A) : ‖(∑ i ∈ range n, f i) / (n:ℂ)‖ ≤ A := by
  rw [norm_div,norm_natCast,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact ((norm_sum_le _ _).trans (sum_le_sum h)).trans_eq (by simp [mul_comm])

theorem Coeff.bound (h : Coeff S C f A) {t : D} (ht : C t) : ‖f t‖ ≤ A := by
  obtain ⟨F,hF,rfl,h⟩ := h
  obtain ⟨n,hn,hm⟩ := ((eventually_gt_atTop 0).and hF.mean).exists
  rw [← hm t]
  apply mean_norm hn
  intro i _
  obtain ⟨g,hg,he⟩ := h (node n i)
  rw [← he t ht]
  exact hg.bound (S.law _) _

theorem Panel.Valid.primitive_bound (hp : P.Valid S C A) {t : D}
    (ht : C t) (hx : ∀ i, ‖P.x t i‖ ≤ 8) :
    ‖P.primitive t‖ ≤ P.r*A := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => A) ?_).trans_eq (by simp)
  intro j hj
  rw [point,term,norm_mul,norm_div,Complex.norm_ofNat]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by linarith [hx (P.tag j)])).trans
    ((hp.controls j (mem_range.mp hj) _ (by simp)).bound ht)

theorem Panel.point_mul (P : Panel ι D) (hj : j < P.r) (t : D) :
    P.point j t * P.s t (P.tag j) = P.coeff j ∅ t * P.x t (P.tag j) := by
  rw [point,term,← Panel.clear (P.mem j hj)]
  ring

theorem Panel.point_frac (P : Panel ι D) (hj : j < P.r) (t : D)
    (hs : P.s t (P.tag j) ≠ 0) :
    P.point j t = P.coeff j ∅ t * (P.x t (P.tag j) / P.s t (P.tag j)) := by
  rw [← mul_div_assoc,eq_div_iff hs]
  exact P.point_mul hj t

def principal (P : Panel ι D) (t : D) := P.x t (P.tag 0) / P.s t (P.tag 0)

theorem Panel.recenter (P : Panel ι D) (t : D) (z : ℂ) :
    P.primitive t - z =
      (∑ j ∈ range P.r, (P.point j t - P.coeff j ∅ t * z)) - P.defect t * z := by
  rw [sum_sub_distrib,← sum_mul,P.sum_coeff,primitive]
  ring

theorem Panel.near (P : Panel ι D) (t : D) (hc : 0 < c)
    (hs : ∀ i, Close c (P.s t i)) (hx : ∀ i, ‖P.x t i‖ ≤ 8) (he : 0 ≤ e)
    (hw : ∀ j < P.r, 0 < j → ‖P.coeff j ∅ t‖ ≤ 4*e)
    (hd : ‖P.defect t‖ ≤ (1/2)^P.h) :
    ‖P.primitive t - principal P t‖ ≤ P.r * (4*e*(8/c + 8/c)) + (1/2)^P.h * (8/c) := by
  have hm (i) : c ≤ ‖P.s t i‖ :=
    (hs i).1.trans ((le_abs_self _).trans (abs_re_le_norm _))
  have hv (i) : ‖P.x t i / P.s t i‖ ≤ 8/c := by
    rw [norm_div]
    exact div_le_div₀ (by norm_num) (hx i) hc (hm i)
  rw [P.recenter]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => 4*e*(8/c+8/c)) ?_).trans_eq (by simp)
    intro j hj
    rw [P.point_frac (mem_range.mp hj) t
      (norm_pos_iff.mp (hc.trans_le (hm _))),← mul_sub,norm_mul]
    by_cases hj' : j = 0
    · rw [hj',principal,sub_self,norm_zero,mul_zero]
      positivity
    exact mul_le_mul (hw j (mem_range.mp hj) (Nat.pos_of_ne_zero hj'))
      ((norm_sub_le _ _).trans (add_le_add (hv _) (hv _))) (norm_nonneg _) (by positivity)
  rw [norm_mul]
  exact mul_le_mul hd (hv _) (norm_nonneg _) (by positivity)

theorem Panel.clean {σ : ℝ} (hw : Working c ε σ ρ)
    (ht : Ready (total σ) (freeCost ε) ρ P.d n a u e P.r K)
    (hl : Strips P.L P.r n) {t : D} (hm : ∀ i, Modest (P.s t i))
    (hs : ∀ i, Close c (P.s t i)) (hx : ∀ i, ‖P.x t i‖ ≤ 8) :
    ‖P.primitive t - principal P t‖ ≤ P.r * (4*e*(8/c + 8/c)) + (1/2)^P.h * (8/c) := by
  apply Panel.near P t hw.pos hs hx ht.lo.le
  · intro j hj hj'
    exact ht.later hl hj hj' _ (fun i => ((hs i).raw (hm i)).trans hw.room)
  exact (ht.remainder hl P.h).raw_bound hw hm ⟨∅,by simp,fun i _ => hs i⟩

end Hubbard.Trig

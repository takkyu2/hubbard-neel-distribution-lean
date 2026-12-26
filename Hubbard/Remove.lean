module

public import Hubbard.Weighted

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]


variable {P Q : (S → B) →L[ℂ] (S → B)} {f D : S → B} {v : S → ℝ} {K r q : ℝ}

/-- Commutation with a pointwise multiplier. -/
def leaves (Q : (S → B) →L[ℂ] (S → B)) (D : S → B) : Prop :=
  ∀ f : S → B, Q (D*f) = D * Q f

theorem U_split {X : Type*} [NormedRing X] [NormedAlgebra ℂ X] [CompleteSpace X]
    {x y : X} (h : Commute x y) (z : ℂ) : U (x+y) z = U x z * U y z := by
  let +nondep : NormedAlgebra ℚ X := .restrictScalars ℚ ℂ X
  rw [U,smul_add,exp_add_of_commute ((h.smul_left z).smul_right z)]
  rfl

theorem U_comm {X : Type*} [NormedRing X] [NormedAlgebra ℂ X] [CompleteSpace X]
    {x y : X} (h : Commute x y) (z : ℂ) : Commute (U x z) y :=
  (h.smul_left z).exp_left

theorem leaves_U (hq : leaves Q D) (z : ℂ) : leaves (U Q z) D := by
  have h : Commute Q (Motion.L D) := ContinuousLinearMap.ext hq
  intro f
  exact DFunLike.congr_fun (U_comm (x:=Q) (y:=Motion.L D) h z).eq f

theorem remove (hp : Commute P Q) (hq : leaves Q D) (z : ℂ) (g : S → B) :
    op (P+Q) D z g = op P D z g := by
  rw [op,U_split hp,add_comm P Q,U_split hp.symm,mul_apply_eq_comp,mul_apply_eq_comp,
    leaves_U hq z,← mul_apply_eq_comp,← U_add,add_neg_cancel,U_zero,one_apply_eq_self]
  rfl

variable [CommMonoid S] {I : Type} [Fintype I]

omit [CompleteSpace B] [Fintype S] in
theorem leaves_source (a : I → ℝ) (k : I → S)
    (h : ∀ i s, D (k i*s) = D s) : leaves (source B a k) D := by
  intro g
  funext s
  simp only [source_apply,Pi.mul_apply,h,Finset.mul_sum,mul_smul_comm]

omit [CompleteSpace B] [Fintype S] in
theorem source_rate (a : I → ℝ) (k : I → S) {d : ℝ}
    (h : ∀ i s, v (k i*s) ≤ v s+d) :
    Rate v (source B a k) ((∑ i, |a i|) * Real.exp d) := by
  intro g K hk hg s
  rw [source_apply,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left ((hg _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (h i s)) hk)) (abs_nonneg _)).trans_eq
  rw [Real.exp_add]
  ring

variable (a : I → ℝ) (k : I → S)

omit [CompleteSpace B] [Fintype S] in
theorem partition_source (p : I → Prop) [DecidablePred p] :
    source B a k =
      source B (fun i : {i // p i} => a i) (fun i => k i) +
      source B (fun i : {i // ¬p i} => a i) (fun i => k i) :=
  (Fintype.sum_subtype_add_sum_subtype p (fun i => ((a i:ℂ)*Complex.I) • shift B (k i))).symm

def density (a : I → ℝ) (p : I → Prop) [DecidablePred p] : ℝ := ∑ i : {i // p i}, |a i|

theorem local_conjugate (p : I → Prop) [DecidablePred p]
    (ha : ∀ i, ¬p i → ∀ s, D (k i*s) = D s)
    {d : ℝ} (h : ∀ i s, v (k i*s) ≤ v s+d)
    (hd : ∀ s, ‖D s‖ ≤ q) (hq : 0 ≤ q) (hf : Fits v f K)
    (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Fits v (op (source B a k) D z f - D*f) (K*q*(Real.exp (2*(density a p*Real.exp d))-1)) := by
  have hq' := leaves_source (D:=D) (fun i : {i // ¬p i} => a i)
    (fun i => k i) (fun i => ha i i.2)
  have hm := sources (E:=B) (fun i : {i // p i} => a i) (fun i => k i)
    (fun i : {i // ¬p i} => a i) (fun i => k i)
  rw [partition_source a k p,remove hm hq']
  have hp := source_rate (B:=B) (fun i : {i // p i} => a i) (fun i => k i) (fun i => h i)
  exact Rate.conjugate hp (by positivity) hd hq hf hk hz

theorem local_row (p : I → Prop) [DecidablePred p]
    (ha : ∀ i, ¬p i → ∀ s, D (k i*s) = D s)
    {d : ℝ} (h : ∀ i s, v (k i*s) ≤ v s+d)
    (hd : ∀ s, ‖D s‖ ≤ q) (hq : 0 ≤ q) (hf : Fits v f K)
    (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) (s : S) :
    ‖op (source B a k) D z f s‖ ≤
      K*Real.exp (v s)*(‖D s‖+q*(Real.exp (2*(density a p*Real.exp d))-1)) := by
  have hu := local_conjugate a k p ha h hd hq hf hk hz s
  rw [Pi.sub_apply,Pi.mul_apply] at hu
  have hg := (norm_mul_le (D s) (f s)).trans (mul_le_mul_of_nonneg_left (hf s) (norm_nonneg _))
  exact (norm_le_norm_sub_add _ (D s * f s)).trans ((add_le_add hu hg).trans_eq (by ring))

end Hubbard.Flip

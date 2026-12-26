module

public import Hubbard.Mesh
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace

namespace Hubbard.Motion
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def L (A : B) : B →L[ℂ] B := ContinuousLinearMap.mul ℂ B A
def R (A : B) : B →L[ℂ] B := (ContinuousLinearMap.mul ℂ B).flip A
def adjoint (A : B) := L A - R A

omit [CompleteSpace B] in
theorem ad_apply (A V : B) : adjoint A V = A*V-V*A := rfl

omit [CompleteSpace B] in
theorem L_pow (A V : B) (n : ℕ) : ((L A)^n) V = A^n * V := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_assoc]
    rfl

omit [CompleteSpace B] in
theorem R_pow (A V : B) (n : ℕ) : ((R A)^n) V = V * A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ,← mul_assoc]
    rfl

theorem exp_L (A V : B) : exp (L A) V = exp A * V := by
  have hh := (expSeries_hasSum_exp (𝕂:=ℂ) (L A)).mapL (ContinuousLinearMap.apply ℂ B V)
  have he := (expSeries_hasSum_exp (𝕂:=ℂ) A).mul_right V
  simp only [expSeries_apply_eq,ContinuousLinearMap.apply_apply,smul_apply,
    L_pow,smul_mul_assoc] at hh he
  exact hh.unique he

theorem exp_R (A V : B) : exp (R A) V = V * exp A := by
  have hh := (expSeries_hasSum_exp (𝕂:=ℂ) (R A)).mapL (ContinuousLinearMap.apply ℂ B V)
  have he := (expSeries_hasSum_exp (𝕂:=ℂ) A).mul_left V
  simp only [expSeries_apply_eq,ContinuousLinearMap.apply_apply,smul_apply,
    R_pow,mul_smul_comm] at hh he
  exact hh.unique he

def move (A V : B) (z : ℂ) := exp (z • A) * V * exp (-(z • A))

theorem move_eq (A V : B) (z : ℂ) : move A V z = exp (z • adjoint A) V := by
  let +nondep : NormedAlgebra ℚ (B →L[ℂ] B) := .restrictScalars ℚ ℝ _
  have he : z • adjoint A = L (z • A) + R (-(z • A)) := by
    ext x
    change z • (A*x-x*A) = (z • A)*x + x * (-(z • A))
    rw [smul_sub,smul_mul_assoc,mul_neg,mul_smul_comm,sub_eq_add_neg]
  have hc : Commute (L (z • A)) (R (-(z • A))) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (mul_assoc _ _ _).symm
  rw [he,exp_add_of_commute hc,mul_apply_eq_comp,exp_L,exp_R,move,mul_assoc]

theorem move_series (A V : B) (z : ℂ) :
    HasSum (fun n : ℕ => ((n.factorial:ℂ)⁻¹ * z^n) • ((adjoint A ^ n) V)) (move A V z) := by
  rw [move_eq]
  have hh := (expSeries_hasSum_exp (𝕂:=ℂ) (z • adjoint A)).mapL
    (ContinuousLinearMap.apply ℂ B V)
  simp only [expSeries_apply_eq,ContinuousLinearMap.apply_apply,smul_apply] at hh
  refine hh.congr_fun (fun n => ?_)
  have hp (k : ℕ) : ((z • adjoint A) ^ k) V = z^k • (adjoint A ^ k) V := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' z,pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,
        smul_apply,map_smul,smul_smul]
  rw [hp,smul_smul]

/-- The constants in this bound are local. There is no restriction on
the operator norm of the extensive generator A. -/
def Growth (A V : B) (C K : ℝ) : Prop :=
  ∀ n : ℕ, ‖(adjoint A ^ n) V‖ ≤ C*K^n*n.factorial

theorem move_le {A V : B} {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    (h : Growth A V C K) {z : ℂ} (hz : ‖z‖*K ≤ 1/2) :
    ‖move A V z‖ ≤ 2*C := by
  have hg : HasSum (fun n : ℕ => C*(1/2:ℝ)^n) (2*C) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left C using 1
    ring
  apply (move_series A V z).norm_le_of_bounded hg
  intro n
  rw [norm_smul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow]
  refine (mul_le_mul_of_nonneg_left (h n) (by positivity)).trans ?_
  have hn : 0 < (n.factorial : ℝ) := by positivity
  calc
    _ = C * (‖z‖*K)^n := by rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr

open Metric

omit [CompleteSpace B] in
theorem bootstrap {f f' : ℂ → B} {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hs : d*r ≤ 1/2) (h0 : ‖f 0‖ ≤ 1)
    (hf : ∀ z, HasDerivAt f (f' z) z)
    (hb : ∀ z, ‖z‖ ≤ r → ‖f' z‖ ≤ ‖f z‖ * d) :
    ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ 2 := by
  let S := closedBall (0:ℂ) r
  have hz : (0:ℂ) ∈ S := mem_closedBall_self hr
  have hc : Continuous (fun z => ‖f z‖) := (continuous_iff_continuousAt.mpr
    (fun z => (hf z).continuousAt)).norm
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_,hz⟩ hc.continuousOn
  have hl (a : ℂ) (ha : a ∈ S) : ‖a‖ ≤ r := by simpa [S] using ha
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=f') (C:=‖f x‖*d) (fun z _ => (hf z).hasDerivWithinAt)
    (fun z h => (hb z (hl z h)).trans (mul_le_mul_of_nonneg_right (hm h) hd))
    (convex_closedBall (0:ℂ) r) hz hx
  rw [sub_zero] at he
  intro z h
  have hzx : ‖f z‖ ≤ ‖f x‖ := hm (by simpa [S])
  have he' := he.trans (mul_le_mul_of_nonneg_left (hl x hx) (by positivity))
  linarith only [he',hzx,h0,norm_le_norm_sub_add (f x) (f 0),mul_le_mul_of_nonneg_left hs
    (norm_nonneg (f x))]

def U (A : B) (z : ℂ) := exp (z • A)
omit [CompleteSpace B] in
theorem U_zero (A : B) : U A 0 = 1 := by simp [U]
theorem U_add (A : B) (x y : ℂ) : U A (x+y) = U A x * U A y := by
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  unfold U
  rw [add_smul,exp_add_of_commute (((Commute.refl A).smul_left x).smul_right y)]

theorem U_cancel (A : B) (x : ℂ) : U A (-x) * U A x = 1 := by
  rw [← U_add,neg_add_cancel,U_zero]

theorem deriv (A : B) (z : ℂ) : HasDerivAt (U A) (U A z * A) z :=
  hasDerivAt_exp_smul_const A z

def patch (A V : B) (w z : ℂ) := U A w * U (A+V) z * U A (-(w+z))

theorem patch_zero (A V : B) (w : ℂ) : patch A V w 0 = 1 := by
  simp only [patch,add_zero,U_zero,mul_one,← U_add,add_neg_cancel]

theorem patch_deriv (A V : B) (w z : ℂ) :
    HasDerivAt (patch A V w) (patch A V w z * move A V (w+z)) z := by
  have hd : HasDerivAt (fun r : ℂ => U A (-(w+r))) (-(A * U A (-(w+z)))) z := by
    simpa only [U,Function.comp_def,Pi.neg_apply,neg_smul,one_smul] using!
      (hasDerivAt_exp_smul_const' A (-(w+z))).scomp z (((hasDerivAt_id' z).const_add w).neg)
  have hb := ((deriv (A+V) z).const_mul (U A w)).mul hd
  change HasDerivAt (patch A V w) (U A w * (U (A+V) z * (A+V)) * U A (-(w+z)) +
      U A w * U (A+V) z * (-(A * U A (-(w+z))))) z at hb
  have he : move A V (w+z) = U A (w+z) * V * U A (-(w+z)) := by simp only [U,move,neg_smul]
  rw [he]
  unfold patch
  rw [mul_assoc (U A w * _),← mul_assoc (U A (-(w+z))),← mul_assoc (U A (-(w+z))),
    U_cancel,one_mul]
  convert hb using 1 <;> first | rfl | noncomm_ring

variable [NormOneClass B]

theorem patch_le {A V : B} {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K) (h : Growth A V C K)
    {w z : ℂ} (hw : (‖w‖+‖z‖)*K ≤ 1/2) (hz : 2*C*‖z‖ ≤ 1/2) :
    ‖patch A V w z‖ ≤ 2 := by
  refine bootstrap (norm_nonneg z) (by positivity) hz (by simp [patch_zero])
    (patch_deriv A V w) ?_ z (le_refl _)
  intro x hx
  apply (norm_mul_le _ _).trans
  refine mul_le_mul_of_nonneg_left (move_le hc hk h ?_) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right ((norm_add_le w x).trans
    (add_le_add (le_refl _) hx)) hk).trans hw

def ordered (A : B) (L : List B) (z : ℂ) := (L.map fun V => U (A+V) z).prod
def relative (A : B) (L : List B) (w z : ℂ) :=
  U A w * ordered A L z * U A (-(w+(L.length:ℂ)*z))

omit [NormOneClass B] in
theorem relative_nil (A : B) (w z : ℂ) : relative A [] w z = 1 := by
  simp only [relative,ordered,List.map_nil,List.prod_nil,List.length_nil,Nat.cast_zero,
    zero_mul,mul_one,add_zero,← U_add,add_neg_cancel,U_zero]

omit [NormOneClass B] in
theorem relative_cons (A V : B) (L : List B) (w z : ℂ) :
    relative A (V::L) w z = patch A V w z * relative A L (w+z) z := by
  unfold relative patch
  rw [mul_assoc (U A w * _),← mul_assoc (U A (-(w+z))),← mul_assoc (U A (-(w+z))),
    U_cancel,one_mul,List.length_cons,Nat.cast_succ]
  rw [show w + (↑L.length + 1)*z = w + z + ↑L.length*z by ring]
  simp only [ordered,List.map_cons,List.prod_cons,mul_assoc]

omit [NormOneClass B] in
theorem analytic (A : B) (L : List B) : Differentiable ℂ (fun z => relative A L 0 z) := by
  have hu (H : B) : Differentiable ℂ (U H) := fun z => (deriv H z).differentiableAt
  have hp (l : List B) : Differentiable ℂ (ordered A l) := by
    induction l with
    | nil => exact differentiable_const _
    | cons V l ih => exact (hu _).mul ih
  exact ((differentiable_const _).mul (hp L)).mul
    ((hu _).comp ((differentiable_const _).add (differentiable_id.const_mul _)).neg)

theorem relative_le {A : B} {C K : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    {L : List B} (h : ∀ V ∈ L, Growth A V C K)
    {w z : ℂ} (hw : (‖w‖+L.length*‖z‖)*K ≤ 1/2) (hz : 2*C*‖z‖ ≤ 1/2) :
    ‖relative A L w z‖ ≤ 2^L.length := by
  induction L generalizing w with
  | nil => simp [relative_nil]
  | cons V L ih =>
    rw [relative_cons,List.length_cons,pow_succ']
    rw [List.length_cons,Nat.cast_succ,add_mul _ (1:ℝ),one_mul] at hw
    apply (norm_mul_le _ _).trans
    refine mul_le_mul (patch_le hc hk (h V (by simp)) ?_ hz)
      (ih (fun W hW => h W (List.mem_cons_of_mem _ hW)) ?_) (norm_nonneg _) (by norm_num)
    · exact le_trans (b:=(‖w‖+(L.length*‖z‖+‖z‖))*K) (mul_le_mul_of_nonneg_right
        (by linarith [show 0 ≤ (L.length:ℝ)*‖z‖ by positivity]) hk) hw
    · exact le_trans (b:=(‖w‖+(L.length*‖z‖+‖z‖))*K) (mul_le_mul_of_nonneg_right
        (by linarith [norm_add_le w z]) hk) hw

end Hubbard.Motion

module

public import Hubbard.Interpolation

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace Set

namespace Hubbard.Flip
open Motion

variable {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

def Fits (v : S → ℝ) (f : S → B) (K : ℝ) : Prop := ∀ s, ‖f s‖ ≤ K*Real.exp (v s)

def Rate (v : S → ℝ) (P : (S → B) →L[ℂ] (S → B)) (r : ℝ) : Prop :=
  ∀ ⦃f K⦄, 0 ≤ K → Fits v f K → Fits v (P f) (K*r)

variable {P R : (S → B) →L[ℂ] (S → B)} {f : S → B} {v : S → ℝ} {K r q : ℝ}

omit [CompleteSpace B] [Fintype S] in
theorem Rate.pow (hp : Rate v P r) (hr : 0 ≤ r) (hf : Fits v f K)
    (hk : 0 ≤ K) (n : ℕ) : Fits v ((P^n) f) (K*r^n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ,← mul_assoc]
    exact hp (by positivity) ih

omit [CompleteSpace B] [Fintype S] in
theorem Rate.add (hp : Rate v P r) (hq : Rate v R q) : Rate v (P+R) (r+q) := by
  intro f K hk hf s
  rw [add_apply,Pi.add_apply,mul_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp hk hf s) (hq hk hf s))

omit [CompleteSpace B] [Fintype S] in
theorem Rate.scale {z : ℂ} (hp : Rate v P r) (hz : ‖z‖ ≤ 1) :
    Rate v (z • P) r := by
  intro f K hk hf s
  rw [smul_apply,Pi.smul_apply,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hp hk hf s)

omit [CompleteSpace B] [Fintype S] [NormedAlgebra ℂ B] in
theorem Fits.mul {D : S → B} (hd : ∀ s, ‖D s‖ ≤ r) (hf : Fits v f K) :
    Fits v (D*f) (K*r) := by
  intro s
  rw [Pi.mul_apply,mul_right_comm K,mul_comm _ r]
  exact (norm_mul_le ..).trans (mul_le_mul (hd s) (hf s) (norm_nonneg _) ((norm_nonneg _).trans (hd s)))

theorem Rate.delta (hp : Rate v P r) (hr : 0 ≤ r) (hf : Fits v f K)
    (hk : 0 ≤ K) :
    Fits v (U P 1 f - f) (K*(Real.exp r-1)) := by
  intro s
  have hh := ((expSeries_hasSum_exp (𝕂:=ℂ) P).mapL
    (ContinuousLinearMap.apply ℂ (S → B) f)).mapL
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : S => B) s)
  have hg := ((expSeries_hasSum_exp (𝕂:=ℝ) r).mul_left K).mul_right (Real.exp (v s))
  have hm := (hasSum_nat_add_iff' 1).mpr hh
  have hn := (hasSum_nat_add_iff' 1).mpr hg
  simp only [expSeries_apply_eq,ContinuousLinearMap.apply_apply,ContinuousLinearMap.proj_apply,
    smul_apply,Pi.smul_apply,Finset.sum_range_one,pow_zero,Nat.factorial_zero,
    Nat.cast_one,inv_one,one_smul,one_apply_eq_self] at hm hn
  rw [← Real.exp_eq_exp_ℝ,mul_one] at hn
  rw [Pi.sub_apply,U,one_smul,mul_sub,mul_one,sub_mul]
  refine hm.norm_le_of_bounded hn fun i => ?_
  rw [norm_smul,norm_inv,Complex.norm_natCast,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (hp.pow hr hf hk (i+1) s) (by positivity)).trans_eq
  ring

theorem Rate.exponential (hp : Rate v P r) (hr : 0 ≤ r) (hf : Fits v f K)
    (hk : 0 ≤ K) : Fits v (U P 1 f) (K*Real.exp r) := by
  intro s
  have hh := hp.delta hr hf hk s
  rw [Pi.sub_apply] at hh
  linarith only [hh,hf s,norm_le_norm_sub_add (U P 1 f s) (f s)]

theorem Rate.U_delta (hp : Rate v P r) (hr : 0 ≤ r) (hf : Fits v f K)
    (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Fits v (U P z f - f) (K*(Real.exp r-1)) := by
  simpa only [U,one_smul] using Rate.delta (hp.scale hz) hr hf hk

theorem Rate.U_bound (hp : Rate v P r) (hr : 0 ≤ r) (hf : Fits v f K)
    (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Fits v (U P z f) (K*Real.exp r) := by
  simpa only [U,one_smul] using Rate.exponential (hp.scale hz) hr hf hk

theorem Rate.conjugate {D : S → B} (hp : Rate v P r) (hr : 0 ≤ r)
    (hd : ∀ s, ‖D s‖ ≤ q) (hq : 0 ≤ q) (hf : Fits v f K)
    (hk : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Fits v (op P D z f - D*f) (K*q*(Real.exp (2*r)-1)) := by
  have hn : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hg := Fits.mul hd (hp.U_bound hr hf hk hn)
  have hh := Fits.mul hd (hp.U_delta hr hf hk hn)
  have hu := hp.U_delta hr hg (by positivity) hz
  intro s
  have he : op P D z f - D*f =
      U P z (D * U P (-z) f) - D * U P (-z) f + D*(U P (-z) f - f) := by
    rw [op,mul_sub,sub_add_sub_cancel]
  rw [he,Pi.add_apply]
  refine (norm_add_le ..).trans ((add_le_add (hu s) (hh s)).trans_eq ?_)
  rw [two_mul,Real.exp_add]
  ring

end Hubbard.Flip

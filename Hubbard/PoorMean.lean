module

public import Hubbard.ExcessTail

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
open Counts
variable {Ω ι : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure ν] {I : Finset ι} {E : ι → Set Ω} {P : Finset ι → Prop}
    {m n d₀ : ℕ}
variable {κ : Type} {J : Finset κ} {U : κ → Finset ι} {h : ℕ}
variable {w : ℝ}


structure Middle (x w : ℝ) : Prop where
  big : Huge w
  small : 10000*w ≤ x

def target (x k w A : ℝ) := k*exp (A*x-4*w)

theorem Middle.pos (hw : Middle x w) : 0 < w := by
  have : 1000000 ≤ w := hw.big
  linarith

theorem Middle.huge (hw : Middle x w) : Huge x := by
  have : 1000000 ≤ w := hw.big
  unfold Huge
  linarith [hw.small]

theorem Middle.dom (hw : Middle x w) (hk : 1 ≤ k) (hA : 1 ≤ A) :
    quota x k 0 ≤ target x k w A := by
  unfold quota target powR
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hk)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hA hw.huge.nn,hw.small,hw.pos]

theorem Middle.quota (hw : Middle x w) (hk : 1 ≤ k) (hA : 1 ≤ A) (hy : 0 ≤ y) :
    quotaN x k y ≤ ⌈target x k w A⌉₊ :=
  (quota_mono (zero_le_one.trans hk) hy).trans (Nat.ceil_mono (hw.dom hk hA))

theorem Middle.payment (hw : Middle x w) (hk : 1 ≤ k) (hA : 1 ≤ A) (ha : 16*w ≤ a) :
    2*(6*w+tiltCap x k) ≤ ↑⌈target x k w A⌉₊*a := by
  have h₀ : 1000000 ≤ w := hw.big
  have h₁ := hw.quota hk hA (le_refl 0)
  have h₂ := quota_mass (y:=0) hw.huge hk (by linarith [hw.small])
    (by simp only [powR,mul_zero,exp_zero];linarith : powR 0 (8/10) ≤ a)
  exact le_trans (by linarith [hw.small] : 2*(6*w+tiltCap x k) ≤ 2*(3*x+tiltCap x k))
    (h₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (by linarith)))



theorem candidate_bound (hk : 1 ≤ k)
    (hj : (J.card:ℝ) ≤ k*exp (A*x+w)) (hu : ∀ j ∈ J, ((U j).card:ℝ) ≤ exp w) :
    ((J.biUnion U).card:ℝ) ≤ ↑⌈target x k w A⌉₊*exp (6*w) := by
  refine (crowd_card hu).trans ((mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (target x k w A)) (exp_pos _).le)
  rw [target,mul_assoc,mul_assoc,← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (zero_le_one.trans hk)

theorem Middle.price (hw : Middle x w) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hb : (d₀:ℝ) ≤ exp w) :
    exp w*(↑⌈target x k w A⌉₊*(d₀+1)) ≤ k*exp (A*x-w) := by
  have h : 1 ≤ target x k w A :=
    hk.trans ((quota_lower hw.huge hk (y:=0) (by linarith [hw.huge.nn])).trans (hw.dom hk hA))
  have h₁ : ↑⌈target x k w A⌉₊ ≤ (2:ℝ)*target x k w A :=
    by linarith only [h,Nat.ceil_lt_add_one (zero_le_one.trans h)]
  have h₂ : (d₀:ℝ)+1 ≤ 2*exp w := by linarith only [hb,one_le_exp hw.pos.le]
  have h₃ : 4 ≤ exp w := by
    have : 1000000 ≤ w := hw.big
    linarith [add_one_le_exp w]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity)
    (by linarith)) (exp_pos _).le)
  rw [show exp w*(2*target x k w A*(2*exp w)) = target x k w A*exp w*exp w*4 by ring]
  refine (mul_le_mul_of_nonneg_left h₃ (by have := zero_le_one.trans h;positivity)).trans_eq ?_
  simp only [target,mul_assoc,← exp_add]
  ring_nf



theorem poor_mean (hw : Middle x w) (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hd : Bias.Dominated μ ν (tiltCap x k)) (hy : 0 ≤ y) (ha : 16*w ≤ a)
    (ht : Tail μ I E P (quotaN x k y) a) (hp : Packable I P d₀)
    (he : ∀ i ∈ I, MeasurableSet (E i)) (hb : (d₀:ℝ) ≤ exp w)
    (hj : (J.card:ℝ) ≤ k*exp (A*x+w)) (hu : ∀ j ∈ J, U j ⊆ I)
    (hs : ∀ j ∈ J, ((U j).card:ℝ) ≤ exp w)
    (hr : ∀ i ∈ I, ((J.filter (fun j => i ∈ U j)).card:ℝ) ≤ exp w) :
    ∑ j ∈ J, ν.real (nearby U E j) ≤ k*exp (A*x-w) := by
  have h : J.biUnion U ⊆ I := biUnion_subset.mpr hu
  have h₁ : Tail μ (J.biUnion U) E P (quotaN x k y) a :=
    fun D hD => ht D (hD.trans h)
  have h₂ : Packable (J.biUnion U) P d₀ :=
    fun D hD => hp D (hD.trans h)
  have h₃ : 1000000 ≤ w := hw.big
  have h₄ := tilted_count h₁ h₂ (fun i hi => he i (h hi)) hd (hw.quota hk hA hy)
    (candidate_bound hk hj hs) (by linarith) (hw.payment hk hA ha)
  apply le_trans (nearby_le ν E (I:=J.biUnion U) (fun j hj => subset_biUnion_of_mem U hj)
    (fun i hi => hr i (h hi)))
  exact (mul_le_mul_of_nonneg_left h₄ (exp_pos _).le).trans (hw.price hk hA hb)


end Hubbard.Cascade

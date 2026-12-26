module

public import Hubbard.RecordDissipation

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange
namespace IMS
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {Y : Finset X} {A B : Operator X} {t u e : ℝ}
    {p q : Config X} {f g : Config X → ℝ} {ι : Type} [Fintype ι]

namespace Frame
variable (D : Frame o) (v : Ket X)

def halfWeight (f : Config X → ℝ) (p : Config X) := Real.exp (f p / 2)

def change (f : Config X → ℝ) (p q : Config X) :=
  Real.exp ((f p-f q)/2) + Real.exp (-((f p-f q)/2)) - 2

omit [Fintype X] in
theorem change_diag (f : Config X → ℝ) (p : Config X) : change f p p = 0 := by
  simp [change];norm_num

omit [Fintype X] in
theorem change_eq (f : Config X → ℝ) (p q : Config X) :
    change f p q * (halfWeight f p * halfWeight f q) = jump (halfWeight f) p q := by
  unfold change halfWeight jump
  have hh := Real.exp_pos (f p/2)
  have hk := Real.exp_pos (f q/2)
  rw [← neg_div,neg_sub,sub_div,sub_div,Real.exp_sub,Real.exp_sub]
  field_simp
  ring

omit [Fintype X] in
theorem change_small {b : ℝ} (hb : b ≤ 1) (hf : |f p - f q| ≤ b) :
    |change f p q| ≤ b^2 := by
  let a := (f p - f q)/2
  have ha : |a| ≤ 1 := by unfold a;rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have h₂ : 2*a^2 ≤ b^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hf 2
    rw [sq_abs] at h
    unfold a
    nlinarith [sq_nonneg b]
  have hu := abs_le.mp (Real.abs_exp_sub_one_sub_id_le ha)
  have hv := abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-a| ≤ 1 by rwa [abs_neg]))
  change |Real.exp a + Real.exp (-a) - 2| ≤ b^2
  apply abs_le.mpr;constructor <;> linarith

def hot (Y : Finset X) (b : ℝ) (i : X) (_ : Config X) := if i ∈ Y then b else 0

def Oscillation (G : Lattice X) (Y : Finset X) (f : Config X → ℝ) (b : ℝ) :=
  ∀ i a p q, Step i (G.next i a) p q → |f p - f q| ≤ hot Y b i p

omit [Fintype X] in
theorem Oscillation.fits {b : ℝ} (hs : Oscillation G Y f b) (hb : b ≤ 1) :
    Fits G (change f) 1 (hot Y b) := by
  intro i a p q h
  rw [one_mul,show hot Y b i q = hot Y b i p from rfl,← pow_two]
  exact change_small (by unfold hot;split;exact hb;norm_num) (hs i a p q h)

theorem hot_coverage (Y : Finset X) (b : ℝ) :
    D.coverage v (hot Y b) = b^2 * Y.card * mass v := by
  have hx (i : X) : mass (D.wave v (hot Y b i)) =
      if i ∈ Y then b^2 * mass v else 0 := by
    rw [mass_wave]
    by_cases hi : i ∈ Y
    · simp only [hot,hi,ite_true,← Finset.mul_sum,D.amplitude_sum]
    simp [hot,hi]
  simp only [coverage,hx,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  ring

theorem hot_loss (Y : Finset X) (b : ℝ) :
    D.loss v (hot Y b) = b^2 * ∑ i ∈ Y, (ev v (bad i)).re := by
  have hx (i : X) : (ev (D.wave v (hot Y b i)) (bad i)).re =
      if i ∈ Y then b^2 * (ev v (bad i)).re else 0 := by
    rw [bad_wave]
    by_cases hi : i ∈ Y
    · simp only [hot,hi,ite_true,← Finset.mul_sum,D.portion_sum]
    simp [hot,hi]
  simp only [loss,hx,Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum]

def tilt (f : Config X → ℝ) := D.wave v (halfWeight f)

theorem tilt_identity (h : Aᴴ = A) (hv : A *ᵥ v = 0) (f : Config X → ℝ) :
    (ev (D.tilt v f) A).re = -D.pair (D.tilt v f) A (change f)/2 := by
  rw [tilt,localization _ _ h,D.pair_wave]
  simp only [ev,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
    Complex.zero_re,zero_sub,neg_div,change_eq]

theorem tilt_estimate {b : ℝ} (hu : 0 < u)
    (h : (Current.shifted G o t u e).PosSemidef)
    (hv : Current.shifted G o t u e *ᵥ v = 0)
    (hs : Oscillation G Y f b) (hb : b ≤ 1) :
    (ev (D.tilt v f) (Current.shifted G o t u e)).re ≤
      u/16 * (b^2 * ∑ i ∈ Y, (ev (D.tilt v f) (bad i)).re) +
      4096*(t^2/u) * (b^2 * Y.card * mass (D.tilt v f)) := by
  rw [tilt_identity _ _ h.isHermitian.eq hv]
  have hr := D.dissipation (D.tilt v f) hu t e (change_diag f) (hs.fits hb)
  rwa [D.hot_coverage,D.hot_loss,one_pow,mul_one] at hr

end Frame

end IMS
end Hubbard.Electron

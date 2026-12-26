module

public import Hubbard.ScaleRange

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}
variable {Q : Design}

set_option maxRecDepth 4096

def potential (j : ℕ) : ℝ := -100/(j:ℝ)^3

theorem potential_step (hj : 1 ≤ j) :
    24*oscillation j ≤ potential (j+1)-potential j := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := zero_lt_one.trans_le hj'
  unfold oscillation potential
  push_cast
  field_simp
  nlinarith only [pow_le_pow_right₀ hj' (by decide : 2 ≤ 3),
    pow_le_pow_right₀ hj' (by decide : 1 ≤ 3),one_le_pow₀ hj' (n:=3),
    sq_nonneg (j:ℝ),hp]

theorem potential_span (hi : 1 ≤ i) (hij : i ≤ j) :
    potential j - potential i ≤ 300*((j:ℝ)-i)*oscillation i := by
  have hx : 0 < (i:ℝ) := by exact_mod_cast hi
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hy := hx.trans_le h
  have he : (i:ℝ) * ((j:ℝ)^2+i*(j:ℝ)+(i:ℝ)^2) ≤ 3*(j:ℝ)^3 := by
    have h₂ := pow_le_pow_left₀ hx.le h 2
    have h₃ := mul_le_mul_of_nonneg_right h hy.le
    have ht := mul_le_mul_of_nonneg_left h₂ hx.le
    linarith only [ht,mul_le_mul_of_nonneg_right h (sq_nonneg (j:ℝ)),
      mul_le_mul_of_nonneg_left h₃ hx.le]
  unfold potential oscillation
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h)]

theorem oscillation_mono (hi : 1 ≤ i) (hj : i ≤ j) :
    oscillation j ≤ oscillation i := by
  have : 0 < (i:ℝ) := by exact_mod_cast hi
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
    (Nat.cast_nonneg _) (Nat.cast_le.mpr hj) 4)

theorem stage_fee (Q : Design) (H r : ℕ) (hj : 1 ≤ j) :
    fee ((Q.stage H r).child j) ≤ 12*oscillation j := by
  by_cases h : j ≤ H <;> simp [fee,Stage.child,Design.stage,Design.rule,Rule.relax,h] <;>
    linarith only [slack_le hj,slack_pos hj]

theorem stage_drift (Q : Design) (H r : ℕ) (hj : 1 ≤ j) :
    fee ((Q.stage H r).child j) + fee ((Q.stage H r).child (j+1)) ≤
      potential (j+1) - potential j := by
  apply le_trans _ (potential_step hj)
  linarith only [stage_fee Q H r hj,stage_fee Q H r (Nat.le_add_left 1 j),
    oscillation_mono hj (Nat.le_succ j)]

theorem Span.band (g : Span Q r) (hH : Enough H) (hl : 128*2^r ≤ L+3) :
    Band L (Q.stage H r).child potential (Q.h/32) (Q.maxTol H r) (lowerRank r)
      (capRank H r) := by
  have h := g.tall.order H
  have hp : 2^(capRank H r) ≤ 2^r := Nat.pow_le_pow_right (by decide) h.2.2.2.2.2.2.le
  refine ⟨by omega,g.nonneg H,fun j hj _ => (g.accurate j hj).sound hH,
    fun j hj _ => g.price hH hj,?_,?_,fun j hj _ => stage_drift Q H r (g.accurate j hj).pos⟩
  · intro j hj _
    have := (g.accurate j hj).pos
    exact mesh_close (i:=j) (r:=j+1) (by omega) (by omega)
  intro j _ _
  change decide (j ≤ H) = false → decide (j+1 ≤ H) = false
  simp only [decide_eq_false_iff_not]
  omega

end Hubbard.Compass.Scaling

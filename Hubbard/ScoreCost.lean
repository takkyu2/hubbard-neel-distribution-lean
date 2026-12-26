module

public import Hubbard.ExponentMargins
public import Hubbard.LogitRates

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset Real
open XY hiding single energy term
namespace Hubbard.Cascade
open Electron Electron.Readout Fermion Record Rotations
variable {x y z u a b c d k K C W N A : ℝ}
variable {X ι : Type} {I : Finset ι} {G : Electron.Lattice X} {Y : ι → Finset X}
   {S S' : Finset X} {f g : Space X → ℝ} {s : ι → Space X → ℝ}
open IMS.Frame
variable [Fintype ι] {q : ι → ℝ} {score : ι → Space X → ℝ}

structure Scores (G : Electron.Lattice X) (x : ℝ) (Y : ι → Finset X)
    (q : ι → ℝ) (score : ι → Space X → ℝ) : Prop where
  huge : Huge x
  degree : Degree univ Y (small x)
  width : ∀ j, powR x (16/100) ≤ q j
  area : ∀ j, (Y j).card ≤ small x * q j
  osc : ∀ j, Slope G (Y j) (score j) (halfSmall x * (q j)⁻¹)

def inverse (q : ι → ℝ) (j : ι) := (q j)⁻¹

theorem Scores.inv (h : Scores G x Y q score) (j : ι) :
    Cap x (inverse q j) (-(16/100)) := inv_cap _ (h.width j)

theorem Scores.fee (h : Scores G x Y q score) (j : ι) :
    (Y j).card * inverse q j^2 * q j ≤ small x := by
  have hn := (pos _ _).trans_le (h.width j)
  rw [inverse,inv_pow,mul_assoc]
  apply (mul_le_mul_of_nonneg_right (h.area j) (by positivity)).trans_eq
  field_simp

theorem Scores.space (h : Scores G x Y q score) (j : ι) :
    (Y j).card * inverse q j^2 ≤ 1 := by
  have hn := (pos _ _).trans_le (h.width j)
  apply le_trans _ (((small_ok x).mul (h.inv j)).unit h.huge (by norm_num))
  rw [inverse,← div_eq_mul_inv,le_div_iff₀ hn]
  exact h.fee j

theorem Scores.site (h : Scores G x Y q score) (i : X) :
    ∑ j, incident Y (inverse q) i j ^ 2 ≤ 1/2 := by
  let T := univ.filter fun j => i ∈ Y j
  have hc : Cap x (T.card:ℝ) (1/10000) := ⟨Nat.cast_nonneg _,h.degree i⟩
  have hi : ∀ j ∈ T, inverse q j ^ 2 ≤ powR x ((↑(2:ℕ):ℝ) * (-(16/100))) :=
    fun j _ => ((h.inv j).pow 2).2
  simp only [incident,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,← sum_filter]
  have hu := sum_le_card_nsmul T _ _ hi
  rw [nsmul_eq_mul] at hu
  exact hu.trans ((hc.mul (generated x _)).half h.huge (by norm_num))

theorem Scores.price (h : Scores G x Y q score) (hW : Cap x W (1/10000)) (j : ι) :
    W * |small x * inverse q j| ≤ 1 := by
  have hg := (small_ok x).mul (h.inv j)
  rw [abs_of_nonneg hg.1]
  exact (hW.mul hg).unit h.huge (by norm_num)

theorem Scores.logit_bound (h : Scores G x Y q score) (j : ι) :
    Slope G (Y j) (logits x score j) (small x * inverse q j) := by
  intro i d r s hr
  rw [logits_diff h.huge.nn]
  have hu := mul_le_mul_of_nonneg_left (h.osc j i d r s hr)
    (show 0 ≤ 100*x by have := h.huge.nn;positivity)
  apply hu.trans
  split
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.huge.logit (h.inv j).1
  rw [mul_zero]

theorem Scores.cost (h : Scores G x Y q score) :
    Cost G Y (inverse q) (logits x score) 1 (small x) := by
  refine ⟨zero_le_one,h.site,h.space,?_⟩
  intro i d r s hr j
  have ht := h.logit_bound j i d r s hr
  have ha := ((small_ok x).mul (h.inv j)).unit h.huge (by norm_num)
  unfold incident
  by_cases hi : i ∈ Y j
  · simp only [hi,ite_true] at ht ⊢
    exact ⟨ht.trans ha,by simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2⟩
  simp only [hi,ite_false] at ht ⊢
  simp [abs_nonpos_iff.mp ht]

end Hubbard.Cascade

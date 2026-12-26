module

public import Hubbard.RepeatedMean

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {q : Plane} {ℓ : ℝ}


def replaceAt (J : Finset ι) (a : ι) (i : ι) := if i ∈ J then i else a

structure Keep (I J : Finset ι) (ε : ℝ) : Prop where
  live : I.Nonempty
  sub : J ⊆ I
  small : ((I \ J).card:ℝ) ≤ ε * I.card
  proper : ε < 1

theorem Keep.some (hi : Keep I J ε) : J.Nonempty := by
  by_contra! he
  have h : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hi.live
  have hb := hi.small
  rw [he,sdiff_empty] at hb
  linarith only [hb,mul_lt_mul_of_pos_right hi.proper h]

theorem Keep.nn (hi : Keep I J ε) : 0 ≤ ε := by
  have h : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hi.live
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hi.small) h

theorem replace_mem {a : ι} (ha : a ∈ J) (i : ι) : replaceAt J a i ∈ J := by
  unfold replaceAt
  split <;> assumption

theorem Keep.repair (hi : Keep I J ε) {a : ι} (ha : a ∈ J) {F : ι → E}
    (hF : ∀ i ∈ I, ‖F i‖ ≤ b) :
    ‖mean I F - mean I (fun i => F (replaceAt J a i))‖ ≤ 2*b*ε := by
  have hp : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hi.live
  have hb := (norm_nonneg (F a)).trans (hF a (hi.sub ha))
  rw [← mean_sub,mean,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (I.card:ℝ)⁻¹),
    inv_mul_le_iff₀ hp]
  apply (norm_sum_le ..).trans
  have h (i : ι) (hy : i ∈ I) : ‖F i-F (replaceAt J a i)‖ ≤
      if i ∉ J then 2*b else 0 := by
    by_cases h : i ∈ J
    · simp [h,replaceAt]
    simp only [ite_eq_left h,replaceAt,ite_eq_right h,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hF i hy) (hF a (hi.sub ha)))
  apply (sum_le_sum h).trans
  rw [← sum_filter,show I.filter (fun i => i ∉ J) = I \ J by ext;simp,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hi.small (by positivity : 0 ≤ 2*b)).trans_eq (by ring)



theorem mean_gap {F G : ι → E} (hi : I.Nonempty) (h : ∀ i ∈ I, ‖F i-G i‖ ≤ b) :
    ‖mean I F-mean I G‖ ≤ b := by
  rw [← mean_sub]
  exact mean_norm hi h

theorem Keep.compare (hi : Keep I J ε) {i₀ : ι} (ha : i₀ ∈ J) {F G : ι → E}
    (hF : ∀ i ∈ I, ‖F i‖ ≤ b) (h : ∀ i ∈ J, ‖F i-G i‖ ≤ d) :
    ‖mean I F-mean I (fun i => G (replaceAt J i₀ i))‖ ≤ 2*b*ε+d :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hi.repair ha hF)
    (mean_gap hi.live fun _ _ => h _ (replace_mem ha _)))

theorem Keep.to_const (hi : Keep I J ε) {v : E} {F : ι → E}
    (hF : ∀ i ∈ I, ‖F i‖ ≤ b) (h : ∀ i ∈ J, ‖F i-v‖ ≤ d) :
    ‖mean I F-v‖ ≤ 2*b*ε+d := by
  obtain ⟨a,ha⟩ := hi.some
  simpa only [mean_const hi.live] using hi.compare (G:=fun _ => v) ha hF h



theorem Keep.mono (hi : Keep I J ε) {T : Finset ι} (hj : J ⊆ T) (ht : T ⊆ I) :
    Keep I T ε :=
  ⟨hi.live,ht,(Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl hj))).trans
    hi.small,hi.proper⟩


end Hubbard.Compass

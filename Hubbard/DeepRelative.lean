module

public import Hubbard.DeepLoss

@[expose] public section
noncomputable section
open Classical Filter Topology
namespace Hubbard.Electron.Charge

open Real
variable {a b u v x y z : ℝ} {m q : ℕ}

open XY ChargeFlow Exchange Support
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)} {ρ β c R t : ℝ} {n : ℕ}



namespace Range
local notation "p₀" => schedule q y ρ
local notation "r₀" => exp (-ρ)
variable (h : Range Y q y ρ β c)
include h



local notation "D₀" => Timing.error p₀ r₀
local notation "J₀" => Timing.jump p₀
local notation "U₀" => Timing.drift p₀
local notation "ξ₀" => Timing.flash p₀



theorem log_floor (hr : β ≤ R) : -(q:ℝ)/4 ≤ log R :=
  (le_log_iff_exp_le (h.bpos.trans_le hr)).mpr (h.floor.trans hr)

theorem small_part (hr : β ≤ R) (hx : LogLe x a) (ha : a ≤ log R-y) : x ≤ R/16 := by
  refine (hx.mono ha).out.trans ?_
  rw [exp_sub,exp_log (h.bpos.trans_le hr)]
  exact div_le_div_of_nonneg_left (h.bpos.le.trans hr) (by norm_num)
    (by linarith only [h.margin])

theorem relative_loss (hr : β ≤ R) : LogLe D₀ (log R-ρ-600*y) :=
  h.error_bound.mono (by linarith only [h.log_floor hr,h.deep,h.yp])

theorem relative_grid (hr : β ≤ R) : LogLe (1/2^q) (log R-200*y) :=
  (LogLe.half q).mono (by linarith only [h.log_floor hr,h.deep,h.yp])

theorem relative_input (hr : β ≤ R) : LogLe c (log R-y) := by
  apply LogLe.of_nonneg h.input
  rw [exp_sub,exp_log (h.bpos.trans_le hr),le_div_iff₀' (exp_pos _)]
  exact h.spare.trans hr

theorem relative_defect (hr : β ≤ R) :
    LogLe (D₀ + burst r₀ J₀ q * R) (log R-ρ+84*y) :=
  (h.relative_loss hr).plus (h.burst_bound.times (.intro_log (h.bpos.trans_le hr)))
    h.two (by linarith only [h.yp]) (by linarith)



theorem relative_swing (he : Even (L+3)) (hs : Ω ⊆ Halo.grow Y (5*q))
    (hJ : LogLe a u) (hR : LogLe b v) :
    LogLe (swing he Ω r₀ a b) (v-ρ+u+3*y) := by
  have hh := h.touch_count he hs
  exact ((hop (ρ:=ρ)).times (hh.times ((h.const (by norm_num : |(8:ℝ)|≤4096)).times
    (hJ.times hR)))).mono (by linarith)

omit h in
theorem jump_bound : LogLe J₀ (80*y) := by rw [jump_eq];exact .exact_exp _

theorem merge_bound (he : Even (L+3)) (hn : n < q)
    (ht : t ∈ Set.Icc 0 (max ((p₀).before (3*q)) (Mask.duration (Halo.grow Y n)))) :
    Affordable he (Halo.grow Y (n+4*q)) t r₀ J₀ D₀ β q := by
  intro S hs R hr
  have hv := h.time_bound (Halo.grow_mono Y (show n ≤ 5*q by omega)) ht
  have hS := hs.trans (Halo.grow_mono Y (show n+4*q ≤ 5*q by omega))
  have h₁ := (h.card hS).times (h.relative_defect hr)
  have h₂ := (h.relative_swing he hS (jump_bound (ρ:=ρ) (q:=q) (y:=y)) (.intro_log (h.bpos.trans_le hr))).times hv
  rw [mergeCost]
  linarith only [h.small_part hr h₁ (by linarith only [h.fast,h.yp]),
    h.small_part hr h₂ (by linarith only [h.fast,h.yp]),h.bpos.trans_le hr]



theorem relative_clean (heS : Ω ⊆ Halo.grow Y (5*q)) (hr : β ≤ R) :
    LogLe (cleanPrice Ω r₀ J₀ D₀ R q) (log R-ρ+86*y) :=
  (((h.const (by norm_num : |(2:ℝ)|≤4096)).times (h.card heS)).times
    (h.relative_defect hr)).mono (by linarith)

theorem diagonal_bound (he : Even (L+3)) (hn : n < q) (hr : β ≤ R) :
    diagonalCost he (Halo.grow Y n) q r₀ J₀ D₀ R c ≤ R := by
  have hs := Halo.grow_mono Y (show n ≤ 5*q by omega)
  have h₁ := h.relative_clean hs hr
  have h₂ := (h.card hs).times (h.relative_defect hr)
  have hj := (h.const (by norm_num : |(2:ℝ)|≤4096)).times
    (jump_bound (ρ:=ρ) (q:=q) (y:=y))
  have h₃ := (h.relative_swing he hs hj (.intro_log (h.bpos.trans_le hr))).times
    (h.duration_bound hs)
  have h₄ := h.relative_input hr
  have h₅ := h.small_part hr h₁ (by linarith only [h.fast,h.yp])
  have h₆ := h.small_part hr h₂ (by linarith only [h.fast,h.yp])
  have h₇ := h.small_part hr h₃ (by linarith only [h.fast,h.yp])
  have h₈ := h.small_part hr h₄ le_rfl
  rw [diagonalCost]
  have hg := h.bpos.trans_le hr
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add h₈ (add_le_add h₆ h₇)) (exp_pos 1).le
  have hu : exp 1 ≤ 4 := by
    have h₉ : 1/2 ≤ exp (-(1/2)) := by linarith only [add_one_le_exp (-(1/2))]
    rw [exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (exp_pos _)] at h₉
    have h₁₀ : exp (1/2) ≤ 2 := by linarith only [h₉]
    have heq : exp 1 = exp (1/2)^2 := by rw [sq,← exp_add];congr 1;norm_num
    rw [heq];nlinarith only [pow_le_pow_left₀ (exp_pos _).le h₁₀ 2]
  linarith only [h₅,hh,hg,mul_le_mul_of_nonneg_right hu hg.le]


end Range
end Hubbard.Electron.Charge

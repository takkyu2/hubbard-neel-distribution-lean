module

public import Hubbard.DeepRelative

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



theorem charge (he : Even (L+3)) (hs : Ω ⊆ Halo.grow Y (5*q)) (hr : β ≤ R) :
    LogLe (chargeError he Ω r₀ J₀ D₀ (2*R) q) (log R-2*ρ-490*y) := by
  have h₁ := (h.const (by norm_num : |(96:ℝ)| ≤ 4096)).times (h.relative_loss hr)
  have hr' := (h.const (by norm_num : |(2:ℝ)| ≤ 4096)).times (.intro_log (h.bpos.trans_le hr))
  have h₂ := ((h.const (by norm_num : |(80:ℝ)| ≤ 4096)).times (h.burst_bound.power 2)).times
    ((jump_bound (ρ:=ρ) (q:=q) (y:=y)).times hr')
  have h₃ := h₁.plus (v:=log R-ρ-500*y) h₂ h.two (by linarith only [h.yp])
    (by norm_num;linarith only [h.fast,h.yp])
  exact ((hop (ρ:=ρ)).times ((h.touch_count he hs).times h₃)).mono (by linarith only [h.yp])

theorem delay (he : Even (L+3)) (hn : n < q) (hr : β ≤ R)
    (ht : t ∈ Set.Icc 0 ((p₀).before (3*q))) :
    LogLe (delayCost he Y n t r₀ J₀ R) (log R-300*y) := by
  have hj := jump_bound (ρ:=ρ) (q:=q) (y:=y)
  have h₁ := (h.touch_count he (Halo.grow_mono Y (show n ≤ 5*q by omega))).times
    (h.const (by norm_num : |(32:ℝ)| ≤ 4096))
  have h₂ := (h.const (by norm_num : |(2:ℝ)| ≤ 4096)).times
    (hj.times (.intro_log (h.bpos.trans_le hr)))
  have h₃ := h.relative_swing he (Halo.grow_mono Y (show n+1 ≤ 5*q by omega)) hj h₂
  have h₄ : LogLe t (ρ/2+2*y) := .of_nonneg ht.1 (ht.2.trans h.before_bound.out)
  exact (h₁.times (h₃.times h₄)).mono (by linarith only [h.fast,h.yp])



theorem price_read (he : Even (L+3)) (hn : n < q) (hr : β ≤ R)
    (ht : t ∈ Set.Icc 0 ((p₀).before (3*q))) :
    LogLe (readCost he Y n q q U₀ t r₀ J₀ D₀ R) (log R-140*y) := by
  have hs := Halo.grow_mono Y (show n ≤ 5*q by omega)
  have hp : LogLe (U₀ * r₀^2) (-8*y) := by rw [pace];exact .exact_exp _
  have h₀ := ((h.const (by norm_num : |(2:ℝ)| ≤ 4096)).times hp).times (h.relative_clean hs hr)
  have h₁ := hp.times (h.delay he hn hr ht)
  have h₂ := (LogLe.exact_exp (2*ρ-8*y)).times (h.charge he hs hr)
  have h₃ := h.count_bound.times (h.relative_grid hr)
  have h₄ := h₁.plus (v:=log R-250*y) h₂ h.two (by linarith only [h.yp]) (by linarith only [h.yp])
  have h₅ := h₄.plus (v:=log R-180*y) h₃ h.two (by linarith only [h.yp]) (by linarith only [h.yp])
  exact h₀.plus h₅ h.two (by linarith only [h.fast,h.yp]) (by linarith only [h.yp])

theorem flash (hr : β ≤ R) : LogLe (flashErr q) (log R-198*y) := by
  have hg := h.count_bound.times (LogLe.half (q+1))
  exact hg.mono (by push_cast;linarith only [h.deep,h.log_floor hr,h.yp])



theorem price_seat (hr : β ≤ R) :
    LogLe (Grid.fee q * seatCost q ξ₀ (R / (p₀).scale)) (log R-16*y) := by
  have h₀ := h.flash hr
  have h₁ := h.sample_fee.times ((LogLe.intro_log (h.bpos.trans_le hr)).over_exp (40*y))
  have h₂ := h₀.plus (v:=log R-34*y) h₁ h.two (by linarith only [h.yp]) (by linarith)
  have h₃ := h₀.plus (v:=log R-28*y) (h.sample_fee.times h₂) h.two
    (by linarith only [h.yp]) (by linarith)
  have h₄ := (h.const (by norm_num : |(3:ℝ)|≤4096)).times h₃
  have hp : 0 < ξ₀ := exp_pos _
  have hb : exp (-6*y) ≤ 2*ξ₀^2 := by
    change exp (-6*y) ≤ 2*exp (-3*y)^2
    rw [sq,← exp_add,show -3*y+ -3*y = -6*y by ring]
    exact le_mul_of_one_le_left (exp_pos _).le (by norm_num)
  exact (h.sample_fee.times (h₄.by_product (by positivity) hb)).mono (by linarith)

theorem step_bound (he : Even (L+3)) (hn : n < q) (hr : β ≤ R)
    (ht : t ∈ Set.Icc 0 ((p₀).before (3*q))) :
    readCost he Y n q q U₀ t r₀ J₀ D₀ R +
      Grid.fee q * seatCost q ξ₀ (R / (p₀).scale) ≤ 2*(U₀*r₀^2)*R := by
  have hu := (h.price_read he hn hr ht).plus (h.price_seat hr) h.two
    (v:=-8*y+log R) (by linarith only [h.yp]) (by linarith only [h.yp])
  have hh := hu.out
  rw [exp_add,exp_log (h.bpos.trans_le hr)] at hh
  rw [pace,mul_assoc]
  exact hh.trans (le_mul_of_one_le_left
    (mul_nonneg (exp_pos _).le (h.bpos.le.trans hr)) (by norm_num))


end Range
end Hubbard.Electron.Charge

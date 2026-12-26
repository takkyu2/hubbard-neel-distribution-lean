module

public import Hubbard.LocalGradient
public import Hubbard.Quadratic

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)

open Infrared Window
variable {I : Type} [Fintype I] [Nonempty I]

theorem raw_gap (u : I → s.sites) :
    |S s.spinLaw u - localMean (born s.v s.gs.1) (zSign s.G) u 2| ≤ 2*s.loss := by
  let a (z : s.Ω) (i : I) := Z (z.1 ∘ up _) (z.2 + u i)
  let b (z : s.Ω) (i : I) := zSign s.G z.1 (z.2 + u i)
  let d (z : s.Ω) (i : I) := defect z.1 (z.2 + u i)
  have he : s.translated.E (fun z => avg (d z)) = s.loss := by
    rw [translated,Law.prod_eval,loss]
    exact congrArg _ (funext fun σ => Window.translated (defect σ) u)
  rw [S,s.spinLaw_eq]
  change |whole s.translated a 2 - whole s.translated b 2| ≤ _
  rw [← he,← Nat.cast_ofNat (n:=2) (R:=ℝ)]
  apply Window.reset
  · exact fun z i => (Z_abs _ _).trans_le (by norm_num)
  · exact fun z i => (zSign_bound _ _ _).trans (by norm_num)
  intro z i
  let x := z.2 + u i
  change |Torus.sign x * bitZ z.1 x - Torus.sign x * zSite z.1 x| ≤ defect z.1 x
  rw [← mul_sub,abs_mul,Torus.sign_abs,one_mul,defect_distance]
  exact half_le_self (defect_nn _ _)

theorem local_approx (hr : s.rate ≤ 1/64) (u : I → s.sites) :
    |S s.rotatedLaw u - localMean (born s.v s.gs.1) (zSign s.G) u 2| ≤
      57344*s.rate^2 := by
  have h := close_block (s.rotate_product hr) u
  have k := s.raw_gap u
  rw [abs_le] at h k ⊢
  constructor <;> linarith only [h,k,s.subsquare hr]



def windowError (a b : ℕ) :=
  80/(a+3:ℝ) + 1638400*(b+3:ℝ)*s.rate + 114688*s.rate^2

theorem blend_window {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) (hc : c ≤ s.L)
    (hr : s.rate ≤ 1/64) :
    s.W a 2 - localMean (born s.v s.gs.1) (zSign s.G) (blend (s.win a) (s.win b)) 2 ≤
      s.windowError a c := by
  have hw : Fit (s.win b) (c+3) (c+3) := by
    intro j
    have he := s.win_value (hb.trans hc) j
    rw [he.1,he.2]
    exact ⟨j.1.val_lt.trans_le (by omega),j.2.val_lt.trans_le (by omega)⟩
  have ht := blend_bound (s.inject (ha.trans hc)) (s.win b) (s.linear_cost hr)
    (mul_nonneg (by norm_num) s.rate_pos.le) (m:=a+3) (b:=c+3)
    (by omega) (by omega) (by omega) (s.fits _) (by simp [Site,Coord,ZMod.card,sq]) hw
  push_cast at ht
  change S s.rotatedLaw (s.win a) - S s.rotatedLaw (blend (s.win a) (s.win b)) ≤ _ at ht
  unfold windowError
  linarith only [ht,(abs_le.mp (s.rotate_window hr a)).1,
    (abs_le.mp (s.local_approx hr (blend (s.win a) (s.win b)))).2]

theorem moment_windows {a b : ℕ} (ha : a ≤ b) (hb : b ≤ s.L)
    (hr : s.rate ≤ 1/64) (k : ℕ) :
    (s.W a k - s.W b k)^2 ≤ 4*(k:ℝ)^2*s.windowError a b := by
  have hh := blend_compare (born s.v s.gs.1) (zSign s.G) (s.win a) (s.win b)
    (fun σ i => (zSign_bound _ _ _).trans (by norm_num)) k
  refine hh.trans ?_
  have hz : s.windowError b b ≤ s.windowError a b := by
    simp only [windowError]
    gcongr
  have hx := s.blend_window ha le_rfl hb hr
  have hy := (s.blend_window le_rfl ha hb hr).trans hz
  unfold W at hx hy
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg (k:ℝ))]

end Sample
end Hubbard

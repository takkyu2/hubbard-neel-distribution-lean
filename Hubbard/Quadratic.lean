module

public import Hubbard.ProbeShift
public import Hubbard.Rotated
public import Hubbard.ElectronicWindow

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Electron

open Window Infrared

variable {Ω I : Type} [Fintype I] [Nonempty I]

theorem mean_square_pair (ρ : Law Ω) (f : Ω → I → ℝ) :
    ρ.E (fun σ => avg (f σ) ^ 2) =
    avg (fun i => avg (fun j => ρ.E fun σ => f σ i * f σ j)) := by
  have he (v : I → ℝ) : avg v ^ 2 = avg (fun i => avg (fun j => v i * v j)) := by
    simp only [sq,avg,Law.mul,Law.mul_right]
  simp only [he,avg_switch]

theorem close_average {x y : I → ℝ} {c : ℝ} (h : ∀ i, |x i-y i| ≤ c) :
    |avg x-avg y| ≤ c := by
  rw [avg,avg,← Law.sub]
  exact Law.abs_bound _ h

theorem close_block {L : ℕ} {ρ τ : Law (Config (Site L))} {c : ℝ}
    (h : ∀ i j, |ρ.E (fun σ => Z σ i * Z σ j) -
      τ.E (fun σ => Z σ i * Z σ j)| ≤ c) (u : I → Site L) :
    |S ρ u - S τ u| ≤ c := by
  rw [S,S,avg_switch,avg_switch]
  apply close_average
  intro x
  simp only [Window.block,mean_square_pair]
  exact close_average fun i => close_average fun j => h _ _



namespace Sample
open Electron.Exchange XY.Square
open scoped Matrix.Norms.L2Operator
variable (s : Sample)

def rotatedLaw := reduced (up s.sites) s.spinRot s.rot_encoded

theorem rotated_read (f : Config s.sites → ℝ) :
    s.rotatedLaw.E f = (born s.rotated s.rot_norm).E (fun σ => f (σ ∘ up _)) :=
  s.dec.expect s.rotated s.rot_norm f

theorem subsquare (hr : s.rate ≤ 1/64) : s.loss ≤ 4096*s.rate^2 := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg s.loss) (s.sqrt_loss_le hr) 2
  rw [Real.sq_sqrt s.loss_nn] at h
  exact h.trans_eq (by ring)

theorem rotate_product (hr : s.rate ≤ 1/64) (i j : s.sites) :
    |s.rotatedLaw.E (fun σ => Z σ i * Z σ j) -
      s.spinLaw.E (fun σ => Z σ i * Z σ j)| ≤ 49152*s.rate^2 := by
  have h := probe_shift s.even s.o s.rate_pos.le s.gs.1 s.sparse (Real.sqrt_nonneg _) i j
  rw [Flow.obs,probe_prod] at h
  change |(ev s.rotated (read _)).re - (ev s.v (read _)).re| ≤ _ at h
  rw [read_ev _ _ s.rot_norm,read_ev _ _ s.gs.1,Complex.ofReal_re,Complex.ofReal_re] at h
  have hx (σ : Config (Mode s.sites)) :
      Z (σ ∘ up _) i * Z (σ ∘ up _) j =
        (Torus.sign i * Torus.sign j) * (bitZ σ i * bitZ σ j) := by
    change Torus.sign i * bitZ σ i * (Torus.sign j * bitZ σ j) = _
    ring
  rw [s.rotated_read,s.spinLaw_eq]
  simp only [hx,Law.mul,← mul_sub,abs_mul,Torus.sign_abs,one_mul]
  linarith only [h,mul_le_mul_of_nonneg_right (s.sqrt_loss_le hr) s.rate_pos.le]

theorem rotate_window (hr : s.rate ≤ 1/64) (b : ℕ) :
    |S s.rotatedLaw (s.win b) - s.W b 2| ≤ 57344*s.rate^2 := by
  have h := close_block (s.rotate_product hr) (s.win b)
  have k := s.estimate_S b
  rw [abs_le] at h k ⊢
  constructor <;> linarith only [h,k,s.subsquare hr]

theorem rotate_full (hr : s.rate ≤ 1/64) :
    |T s.rotatedLaw - s.M 2| ≤ 57344*s.rate^2 := by
  simpa only [S,T,s.full_block,avg,Law.const,s.full_W] using s.rotate_window hr s.L

theorem linear_cost (hr : s.rate ≤ 1/64) :
    ShiftBound s.rotatedLaw (32768*s.rate) :=
  response_bound s.even s.spinRot s.rot_encoded (mul_nonneg (by norm_num) s.rate_pos.le)
    (s.gap_bound hr)

theorem strong_estimate {b : ℕ} (hb : b ≤ s.L) (hr : s.rate ≤ 1/64) :
    s.W b 2 - s.M 2 ≤ 40/(b+3:ℝ) +
      983040*(s.L+3:ℝ)*s.rate + 114688*s.rate^2 := by
  have hh : S s.rotatedLaw (s.win b) - T s.rotatedLaw ≤
      40/(b+3:ℝ) + 30*(s.L+3:ℝ)*(32768*s.rate) := by
    have ht := dyadic (s.inject hb) (s.linear_cost hr)
      (mul_nonneg (by norm_num) s.rate_pos.le) (m:=b+3)
      (by omega) (by omega) (s.fits hb) (by simp [Site,Coord,ZMod.card,sq])
    push_cast at ht
    exact ht
  linarith only [hh,(abs_le.mp (s.rotate_window hr b)).1,(abs_le.mp (s.rotate_full hr)).2]

end Sample
end Hubbard

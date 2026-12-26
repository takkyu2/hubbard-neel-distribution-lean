module

public import Hubbard.Dyadic
public import Hubbard.Sharp

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)

open Window Infrared

def spinLaw : Law (Config s.sites) := reduced (up _) s.encoded s.norm_encoded

theorem spinLaw_eq (f : Config s.sites → ℝ) :
    s.spinLaw.E f = (born s.v s.gs.1).E (fun σ => f (σ ∘ up _)) := s.dec.expect s.v s.gs.1 f

theorem win_value {b : ℕ} (hb : b ≤ s.L) (i : Site b) :
    (s.win b i).1.val = i.1.val ∧ (s.win b i).2.val = i.2.val := by
  have hx := i.1.val_lt
  have hy := i.2.val_lt
  simp only [win,project,liftSite,Function.Embedding.coeFn_mk,Int.cast_natCast]
  exact ⟨ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)⟩

def inject {b : ℕ} (hb : b ≤ s.L) : Site b ↪ s.sites where
  toFun := s.win b
  inj' := by
    intro i j h
    have h₁ := s.win_value hb i
    have h₂ := s.win_value hb j
    rw [h] at h₁
    exact Prod.ext (ZMod.val_injective _ (h₁.1.symm.trans h₂.1))
      (ZMod.val_injective _ (h₁.2.symm.trans h₂.2))

theorem fits {b : ℕ} (hb : b ≤ s.L) : Fit (s.inject hb) (b+3) (b+3) := by
  intro i
  change (s.win b i).1.val < _ ∧ (s.win b i).2.val < _
  rw [(s.win_value hb _).1,(s.win_value hb _).2]
  exact ⟨i.1.val_lt,i.2.val_lt⟩

theorem aux_block (b : ℕ) (σ : Config (Mode s.sites)) (x : s.sites) :
    Window.block (Infrared.Z (σ ∘ up _)) (s.win b) x =
      Torus.sign x * avg (s.aux b (σ,x)) := by
  rw [Window.block,avg,avg,← Law.mul]
  refine congrArg _ (funext fun i => ?_)
  unfold Infrared.Z
  rw [Torus.sign_add s.even]
  simp only [win,Torus.sign_project s.even,mul_assoc]
  rfl

theorem aux_S (b : ℕ) :
    S s.spinLaw (s.win b) = Window.whole s.translated (s.aux b) 2 := by
  rw [S,s.spinLaw_eq,Window.whole,translated,Law.prod_eval]
  apply congrArg
  funext σ
  change avg _ = avg (fun x => avg (s.aux b (σ,x))^2)
  simp only [s.aux_block,mul_pow,show ∀ x : s.sites, Torus.sign x ^ 2 = 1
    from fun x => by rw [sq,Torus.sign_sq],one_mul]

theorem full_block (v : s.sites → ℝ) (x : s.sites) :
    Window.block v (s.win s.L) x = avg v := by
  have he (i : s.sites) : s.win s.L i = i := by simp [win,project,liftSite]
  simp only [Window.block,avg_eq,he]
  rw [show ∑ i : s.sites, v (x+i) = ∑ i, v i from Equiv.sum_comp (Equiv.addLeft x) v]

theorem full_S : S s.spinLaw (s.win s.L) = T s.spinLaw := by
  simp only [S,T,s.full_block,avg,Law.const]

theorem full_W (k : ℕ) : s.W s.L k = s.M k := by
  rw [W,M,zmoment _ _ _ s.gs.1]
  simp only [localMean,Window.whole,s.full_block,avg,Law.const]

theorem estimate_S (b : ℕ) : |S s.spinLaw (s.win b) - s.W b 2| ≤ 2*s.loss := by
  rw [s.aux_S]
  simpa using s.distance b 2

theorem estimate_T : |T s.spinLaw - s.M 2| ≤ 2*s.loss := by
  simpa only [s.full_S,s.full_W] using s.estimate_S s.L

theorem step_cost (hr : s.rate ≤ 1/64) :
    ShiftBound s.spinLaw (Real.sqrt (560000*s.rate)) := by
  have hp : 0 < s.rate := div_pos s.ht s.hu
  apply response_bound s.even s.encoded s.norm_encoded (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact s.spin_excess hr

theorem whole_estimate {b : ℕ} (hb : b ≤ s.L) (hr : s.rate ≤ 1/64) :
    s.W b 2 - s.M 2 ≤ 40/(b+3:ℝ) +
      30*(s.L+3:ℝ)*Real.sqrt (560000*s.rate) + 64*s.rate := by
  have hh : S s.spinLaw (s.win b) - T s.spinLaw ≤
      40/(b+3:ℝ) + 30*(s.L+3:ℝ)*Real.sqrt (560000*s.rate) := by
    have ht := dyadic (s.inject hb) (s.step_cost hr) (Real.sqrt_nonneg _) (m:=b+3)
      (by omega) (by omega) (s.fits hb) (by simp [Site,Coord,ZMod.card,sq])
    push_cast at ht
    exact ht
  linarith only [hh,(abs_le.mp (s.estimate_S b)).1,(abs_le.mp s.estimate_T).2,s.loss_le]

end Sample
end Hubbard

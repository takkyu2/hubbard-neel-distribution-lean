module

public import Hubbard.Reach

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open TimedInput Cube.Rates
namespace Bounds
variable {k H n M b j : ℕ} {A t h x y z s τ T R ε η ξ C : ℝ}
    {K : Kit (2*(H*n)) n τ}



variable {p α δ : ℝ}
def timescale (x : ℝ) := Real.log x / 100

theorem tighten (w : Range H j M b k A t h x y z)
    (hn : 4*x ≤ (n:ℝ)*s) (hd : (n:ℝ) ≤ z) (hu : s ≤ y) :
    Range H n M b k 1 t h x y z := by
  refine ⟨w.large,w.middle,w.room,w.sites,w.overlap,w.near,w.far,w.slots,w.powers,
    ?_,hd,hn.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)),zero_le_one,
    Real.one_le_exp w.z_pos.le,w.lower,w.upper,w.lo,w.hi⟩
  linarith [w.far,w.near,w.room,w.z_pos]



theorem timescale_limit : Tendsto timescale atTop atTop :=
  Real.tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ) < 100)

theorem horizon_eventually (k : ℕ) (hp : 2 ≤ p) (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, let s := timescale x; (depth x s:ℝ) ≤ δ*x ∧ Horizon k (depth x s) x (p*Real.log x) (δ*x) s := by
  filter_upwards [timescale_limit.eventually (eventually_ge_atTop (1280*((k:ℝ)+3))),
    timescale_limit.eventually (eventually_ge_atTop (8/δ)),
    eventually_ge_atTop (2/δ)] with x ha hs hx
  have hx' : 0 < x := (div_pos (by norm_num) hd).trans_le hx
  have hs' : 0 < timescale x := (div_pos (by norm_num) hd).trans_le hs
  have hz : 100*timescale x = Real.log x := by unfold timescale;ring
  have hd' := (div_le_iff₀ hd).mp hs
  have hn : 4*x/timescale x ≤ δ*x/2 := by
    rw [div_le_iff₀ hs']
    linarith [mul_le_mul_of_nonneg_right hd' hx'.le]
  have hv : (depth x (timescale x):ℝ) < 4*x/timescale x+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨by linarith [(div_le_iff₀ hd).mp hx],ha,?_,?_,(div_le_iff₀ hs').mp (Nat.le_ceil _)⟩
  · rw [hz];exact le_mul_of_one_le_left (by linarith) (by linarith)
  have he : 1/δ ≤ Real.exp (18*timescale x) := exp_ge
    ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 8) hd.le).trans (by linarith))
  have hh : Real.exp (82*timescale x) * Real.exp (18*timescale x) = x := by
    rw [← Real.exp_add,show 82*timescale x+18*timescale x = Real.log x by linarith,
      Real.exp_log hx']
  have hj := mul_le_mul_of_nonneg_left he (Real.exp_pos (82*timescale x)).le
  rw [hh,← mul_div_assoc,mul_one,div_le_iff₀ hd] at hj
  linarith



theorem choose_all (k : ℕ) (hp : 2 ≤ p) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {H M b : ℕ} {A t h : ℝ}, Window H M b A t h x p α δ →
      let s := timescale x; let y := p*Real.log x; let n := depth x s
      Horizon k n x y (δ*x) s ∧ Range H n M b (cutoff x) 1 t h x y (δ*x) := by
  filter_upwards [horizon_eventually k hp hd,eventually_range hp ha hd hd'] with x hv hr
  intro H M b A t h w
  obtain ⟨hn,hk⟩ := hv
  exact ⟨hk,tighten (hr w) hk.accuracy hn (by linarith [hk.pos,hk.tall])⟩

theorem convert (hx : 0 < x) (r : ℝ) :
    x^(r/100) = Real.exp (r*timescale x) := by
  rw [Real.rpow_def_of_pos hx];unfold timescale;congr 1;ring

theorem shrink (hx : 0 < x) (ha : 1280 ≤ timescale x) :
    8*Real.exp (-45*timescale x) ≤ x^(-(1:ℝ)/3) := by
  have ht : 8 ≤ Real.exp (timescale x) := exp_ge (by linarith)
  apply (times (by norm_num) ht le_rfl).trans
  rw [Real.rpow_def_of_pos hx,Real.exp_le_exp]
  unfold timescale at *
  linarith



/-- Short spin exchange with arbitrarily many diagonal factors. Both constants
and the threshold are independent of the torus side and the quantum state. -/
theorem moderate (k : ℕ) (hp : 2 ≤ p) (ha : α < 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ {L H M b : ℕ} {A t u h : ℝ} (he : Even (L+3)), 0 < u →
      Window H M b A (t/u) h x p α δ →
      ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
      ∀ {I : Type} [Fintype I] (Z : I → Finset (Site L)) (V : I → Operator (Site L)),
      (∀ i, Family (squareBox he) (Z i) k H (x^((-86:ℝ)/100)) (x^((109:ℝ)/100)) A (V i)) →
      (∀ v, (Cube.labels Z v).card ≤ b) → (∀ i, (Z i).card ≤ M) →
      ∀ {φ : Ket (Site L)}, Half (spinOrder _) φ → mass φ = 1 →
      h * |(ev φ (Complex.I • ∑ i, V i)).re| ≤
        Fintype.card I*h^2*Real.exp (71*δ*x) + x^(-(1:ℝ)/3) *
          (energy (squareBox he) (spinOrder _) t u φ - energy (squareBox he) (spinOrder _) t u ψ)/u := by
  filter_upwards [choose_all k hp ha hd hd',eventually_gt_atTop (0:ℝ),
    timescale_limit.eventually (eventually_ge_atTop 1280)] with x hR hx hs
  intro L H M b A t u h he hu hw ψ hg I _ Z V hv hc hm φ hf hn
  obtain ⟨a,w⟩ := hR hw
  rw [convert hx (-86),convert hx 109] at hv
  have ht := finite_form a w he hw.pos hw.size (Cube.Rates.normalize hu hg) Z V hv hc hm hf hn
  rw [energy_units _ _ _ hu,energy_units _ _ _ hu,← mul_assoc 71,← sub_div,← mul_div_assoc] at ht
  exact ht.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (shrink hx hs) (sub_nonneg.mpr (hg.2.2 φ hn hf))) hu.le))


end Bounds
end Signal
end Record
end Hubbard.Electron

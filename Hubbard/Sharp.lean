module

public import Hubbard.Minimum

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)

open Exchange
open scoped Matrix.Norms.L2Operator


theorem excite_control :
    (ev s.v (Exchange.sum s.G (excite s.o))).re ≤
      16 * (Fintype.card s.sites:ℝ) * Real.sqrt s.loss := by
  have he (e : Edge s.sites) : (ev s.v (excite s.o e.1 (tip s.G e))).re ≤
      8 * Real.sqrt s.loss := by
    have h := Bound.left s.gs.1 (make_norm s.o e.1 (tip s.G e)) (bad_adj e.1) (s.sparse e.1)
    rw [born_pair s.o (show e.1 ≠ tip s.G e from s.G.ne e.1 e.2)] at h
    rw [excite, ev_add,ev_adjoint,Complex.add_re,Complex.conj_re]
    linarith only [(Complex.re_le_norm _).trans h]
  rw [Exchange.sum,ev_sum,Complex.re_sum]
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ => he e).trans_eq ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
  push_cast
  ring

private theorem sharpen {d v r t u c h x : ℝ} (hv : 0 < v) (ht : 0 < t)
    (hu : 0 < u) (hr : t / u = r) (hb : r ≤ 1/64)
    (hs : x^2 = 2*d/v) (hn : -t*h + u*d ≤ 0)
    (hw : h-c ≤ 32*d) (hc : c ≤ 16*v*x) : x ≤ 64*r := by
  have hn' : d ≤ r*h := by rw [← hr,div_mul_eq_mul_div,le_div_iff₀ hu]; linarith only [hn]
  have hp : 0 < r := hr ▸ div_pos ht hu
  rw [eq_div_iff hv.ne'] at hs
  by_cases hz : 0 < x
  · apply le_of_mul_le_mul_right _ (mul_pos hv hz)
    linarith only [mul_le_mul_of_nonneg_left (show h ≤ 16*v*x + 32*d by
      linarith only [hw,hc]) hp.le,hn',hs,mul_le_mul_of_nonneg_left hb
        (show 0 ≤ d by linarith only [hs,mul_nonneg (sq_nonneg x) hv.le])]
  linarith

theorem sqrt_loss_le (hr : s.rate ≤ 1/64) : Real.sqrt s.loss ≤ 64*s.rate := by
  have he := Ground.nonpos s.gs
  rw [energy_eq] at he
  have hd := (Complex.re_le_norm _).trans (rest_total s.even s.o s.gs.1 s.gs.2.1)
  rw [ev_sub,Complex.sub_re] at hd
  exact sharpen (by positivity) s.ht s.hu rfl hr
    ((Real.sq_sqrt s.loss_nn).trans s.loss_eq) he hd s.excite_control

theorem gain_cap : 2 - 4*Torus.heisMinimum s.L ≤ 24 := by
  obtain ⟨φ,hn,hs,hg⟩ := trial s.even s.o
  have h := hs.sparse.gain s.even s.o hn le_rfl
  rw [mul_zero,abs_nonpos_iff, sub_eq_zero] at h
  have hv (e : Edge s.sites) :
      (ev φ (effective s.o s.G e.1 (tip s.G e))).re ≤ 6 :=
    (Complex.re_le_norm _).trans ((Bound.unit hn _).trans (norm_effective _ _ _ _))
  have hc := Finset.sum_le_card_nsmul Finset.univ _ _ (fun e _ => hv e)
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at hc
  push_cast at hc
  apply le_of_mul_le_mul_left _ (volume_pos s.L)
  rw [← hg,h,Exchange.sum,ev_sum,Complex.re_sum]
  change _ ≤ (Fintype.card s.sites:ℝ) * 24
  linarith only [hc]

theorem spin_excess (hr : s.rate ≤ 1/64) :
    heisEnergy s.state - Torus.heisMinimum s.L ≤ 560000*s.rate := by
  have hp : 0 ≤ s.rate := (div_pos s.ht s.hu).le
  linarith only [s.compare hr,s.sqrt_loss_le hr,hp,
    mul_le_mul_of_nonneg_left s.gain_cap hp]

end Sample
end Hubbard

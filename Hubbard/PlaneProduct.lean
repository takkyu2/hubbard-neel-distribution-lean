module

public import Hubbard.PlaneAverage

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY Finset
open scoped ComplexConjugate
namespace Hubbard.Electron
open Fermion
namespace Readout
open Rotations Record Record.Signal Trig
variable {X : Type} [Fintype X] {G : Lattice X} {a : Vector}
  {Y : Finset X} {H : ℕ} {b x ξ A B θ : ℝ} {f g : Space X → ℂ}
variable {p : Plane} {σ : ℝ} {w v : X → ℝ} {C : Space X → Prop}

theorem Plane.product (p : Plane) (w v : X → ℝ) (r : Space X) :
    p.planar w r * (sense v p.t r:ℂ) - p.planar v r * (sense w p.t r:ℂ) =
      ∑ i, ∑ j, p.pair (r i) (r j) * (Complex.I * (w i:ℂ) * (v j:ℂ)) := by
  simp only [planar,sense,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  conv_lhs => lhs; rw [sum_comm]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination (w i:ℂ) * (v j:ℂ) * p.det (r i) (r j)

def Reach (G : Lattice X) (Y : Finset X) (H : ℕ) (w v : X → ℝ) :=
  ∀ i j, w i ≠ 0 → v j ≠ 0 → route G Y H i j

variable (hσ : 0 < σ)

theorem Plane.pair_span (p : Plane) {i j : X} (hr : Reach G Y H w v) :
    Span (p.scope G Y H b hσ) C (fun r => p.pair (r i) (r j) *
      (Complex.I * (w i:ℂ) * (v j:ℂ))) (|w i| * |v j|) := by
  by_cases hi : w i = 0
  · simp only [hi,Complex.ofReal_zero,mul_zero,zero_mul,abs_zero]
    exact .zero
  by_cases hj : v j = 0
  · simp only [hj,Complex.ofReal_zero,mul_zero,abs_zero]
    exact .zero
  have h := Span.pair (i:=i) (j:=j) (S:=p.scope G Y H b hσ)
    (hr _ _ hi hj) (Coeff.const _ C (Complex.I * (w i:ℂ) * (v j:ℂ)))
  simpa only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul] using! h

theorem Plane.bilinear (p : Plane) (hw : (∑ i, |w i|) ≤ 1) (hv : (∑ i, |v i|) ≤ 1)
    (hr : Reach G Y H w v) :
    Span (p.scope G Y H b hσ) C
      (fun r => p.planar w r * (sense v p.t r:ℂ) - p.planar v r * (sense w p.t r:ℂ)) 1 := by
  simp_rw [p.product]
  refine (Span.sum (A:=fun i => ∑ j, |w i| * |v j|) univ (fun i _ =>
    Span.sum (A:=fun j => |w i| * |v j|) univ (fun j _ =>
      p.pair_span hσ (i:=i) (j:=j) hr))).mono ?_
  simp only [← mul_sum,← sum_mul]
  exact (mul_le_of_le_one_right (by positivity) hv).trans hw

end Readout
end Hubbard.Electron

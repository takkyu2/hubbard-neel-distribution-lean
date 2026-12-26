module

public import Hubbard.AlignedSum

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

def route (G : Lattice X) (Y : Finset X) (H : ℕ) (i j : X) : Prop :=
  i = j ∨ ∃ d, Current.Walk G Y i j d ∧ 4*d+1 ≤ H

def reading (a : Vector) (r : Space X) (i : X) := axisValue a (r i)

theorem aligned_atom {i j : X} (hij : route G Y H i j)
    (hb : 0 ≤ b) (hm : b*x ≤ θ) (hx : x ≤ ξ)
    (v : Freq Y b) (hv : v.val.2 ≤ x) (z : ℂ) :
    Aligned G a Y H θ ξ ‖z‖ (fun r =>
      (((wedge a (r i) (r j):ℂ) * (z * Trig.value (reading a) v r)).re:ℂ)) := by
  rcases hij with rfl|⟨d,hw,hd⟩
  · have he (r : Space X) : wedge a (r i) (r i) = 0 := by unfold wedge;ring
    simp only [he,Complex.ofReal_zero,zero_mul,Complex.zero_re]
    exact .zero (norm_nonneg _)
  refine ⟨Bool,inferInstance,fun q => ⟨i,j,v.val.1,d,q⟩,fun q => if q then -z.im else z.re,
    fun _ => ⟨hw,hd,?_,v.property.2.1.trans (hv.trans hx)⟩,?_,?_⟩
  · exact fun k hk => (v.property.2.2 k hk).trans
      ((mul_le_mul_of_nonneg_left hv hb).trans hm)
  · simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,abs_neg,two_mul]
      using add_le_add (Complex.abs_im_le_norm z) (Complex.abs_re_le_norm z)
  funext r
  simp only [Trig.value,reading,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    Packet.atAxis,Cube.coordinate,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_neg,Complex.ofReal_zero]
  ring

theorem aligned_limit {i j : X} (hij : route G Y H i j)
    (hb : 0 ≤ b) (hm : b*x ≤ θ) (hx : x ≤ ξ)
    (hf : Limited Y (reading a) b x A f) :
    Aligned G a Y H θ ξ A (fun r => (((wedge a (r i) (r j):ℂ) * f r).re:ℂ)) := by
  obtain ⟨J,F,v,c,hv,hc,rfl⟩ := hf
  simp only [mul_sum,Complex.re_sum,Complex.ofReal_sum]
  exact (Aligned.sum univ (fun q => ‖c q‖) _
    (fun q _ => aligned_atom hij hb hm hx (v q) (hv q) (c q))).mono hc

structure Oriented (G : Lattice X) (S : Scope X (Space X)) (H : ℕ) (u : ℝ → Vector) : Prop where
  nonneg : 0 ≤ S.b
  axis : S.axis = fun φ => reading (u φ)
  cross : ∀ i j φ r, mix φ (S.wedge i j r) = wedge (u φ) (r i) (r j)
  near : ∀ i j, S.near i j → route G S.Y H i j
  unit : ∀ φ, Direction (u φ)

theorem Oriented.aligned {S : Scope X (Space X)} {u : ℝ → Vector} {φ : ℝ}
    (h : Oriented G S H u) (hm : S.b*x ≤ θ) (hx : x ≤ ξ)
    (hf : Focus S φ x f A) :
    Aligned G (u φ) S.Y H θ ξ A (fun r => ((f r).re:ℂ)) := by
  induction hf with
  | zero =>
    simp only [Complex.zero_re,Complex.ofReal_zero]
    exact .zero le_rfl
  | pair hij hL =>
    rw [h.axis] at hL
    simp only [h.cross]
    exact aligned_limit (h.near _ _ hij) h.nonneg hm hx hL
  | add _ _ ha hb =>
    simp only [Complex.add_re,Complex.ofReal_add]
    exact ha.add hb
  | mono _ hc ih => exact ih.mono hc

end Readout
end Hubbard.Electron

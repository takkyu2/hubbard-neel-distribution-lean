module

public import Hubbard.SpinPlane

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

def Plane.scope (p : Plane) (G : Lattice X) (Y : Finset X) (H : ℕ) (b : ℝ)
    {σ : ℝ} (hσ : 0 < σ) : Scope X (Space X) where
  Y := Y
  b := b
  σ := σ
  pos := hσ
  axis := fun φ => reading (p.axis φ)
  wedge := fun i j r => p.pair (r i) (r j)
  near := route G Y H

variable (hσ : 0 < σ)

theorem Plane.oriented (p : Plane) (hb : 0 ≤ b) :
    Oriented G (p.scope G Y H b hσ) H p.axis :=
  ⟨hb,rfl,fun _ _ φ _ => p.wedge_rotation φ _ _,fun _ _ h => h,p.unit⟩

def sense (w : X → ℝ) (a : Vector) (r : Space X) := ∑ i, w i * axisValue a (r i)

def Plane.planar (p : Plane) (w : X → ℝ) (r : Space X) := ∑ i, (w i:ℂ)*p.z (r i)

theorem Plane.planar_eq (p : Plane) (w : X → ℝ) (r : Space X) :
    p.planar w r = project2 (sense w p.a r) (sense w p.e r) := by
  apply Complex.ext <;> simp [planar,sense,z,Complex.re_sum,Complex.im_sum]

theorem sense_bound (h : ∑ i, |w i| ≤ 1) (ha : Direction a) (r : Space X) :
    |sense w a r| ≤ 3/2 := by
  have hh := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 3/2)
  rw [one_mul,sum_mul] at hh
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum ?_).trans hh
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Hubbard.Signal.component_bound ha _) (abs_nonneg _)

theorem Plane.modest (p : Plane) (h : ∑ i, |w i| ≤ 1) (r : Space X) :
    Modest (p.planar w r) := by
  rw [planar_eq]
  simpa only [Modest,project2_re,project2_im] using
    And.intro ((sense_bound h p.ha r).trans (by norm_num : (3:ℝ)/2 ≤ 8))
      ((sense_bound h p.he r).trans (by norm_num : (3:ℝ)/2 ≤ 8))

theorem Plane.planar_mix (p : Plane) (φ : ℝ) (w : X → ℝ) (r : Space X) :
    mix φ (p.planar w r) = sense w (p.axis φ) r := by
  simp only [planar,mix,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    mul_sum,← sum_add_distrib,sense]
  refine sum_congr rfl fun i _ => ?_
  rw [← p.rotation]
  unfold mix
  ring

theorem Plane.carrier (p : Plane) (hw : Trig.Normal Y b w) (hy : ∀ i ∉ Y, w i = 0) (φ : ℝ) :
    Carrier ((p.scope G Y H b hσ).waves φ) (Trig.price σ) σ
      (fun t => realInput φ (p.planar w t)) := by
  have he (r : Space X) : realInput φ (p.planar w r) =
      (1/16) * (∑ i ∈ Y, w i * reading (p.axis φ) r i) := by
    rw [realInput,p.planar_mix,sense,← sum_subset (subset_univ Y)
      (fun i _ hi => show w i * axisValue (p.axis φ) (r i) = 0 by rw [hy _ hi,zero_mul])]
    unfold reading
    ring
  simp_rw [he]
  exact hw.average (s:=1/16) (reading (X:=X) (p.axis φ)) σ (by norm_num)

end Readout
end Hubbard.Electron

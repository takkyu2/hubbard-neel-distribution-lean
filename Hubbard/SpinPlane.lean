module

public import Hubbard.AngularSymbol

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

structure Plane where
  a : Vector
  e : Vector
  ha : Direction a
  he : Direction e
  orth : dot a e = 0

def Plane.t (p : Plane) : Vector := cross p.a p.e

theorem Plane.ht (p : Plane) : Direction p.t := by
  have h : dot p.t p.t = 1 := by
    rw [Plane.t,cross_sq,dot_unit p.ha,dot_unit p.he,p.orth];norm_num
  simpa only [Direction,pow_two,dot] using h

theorem Plane.exists_axis (ha : Direction a) : ∃ p : Plane, p.a = a := by
  obtain ⟨θ,φ,rfl⟩ := pole_all ha
  refine ⟨⟨_,(-Real.sin φ,Real.cos φ,0),ha,?_,?_⟩,rfl⟩
  · simp [Direction,Real.sin_sq_add_cos_sq]
  unfold dot pole
  ring

theorem triple_cross (u v w : Vector) :
    cross u (cross v w) = (dot u w) • v - (dot u v) • w := by
  ext <;> simp [cross,dot] <;> ring

theorem Plane.at_cross (p : Plane) : cross p.a p.t = -p.e := by
  rw [t,triple_cross,p.orth,dot_unit p.ha,one_smul,zero_smul,zero_sub]

theorem Plane.et_cross (p : Plane) : cross p.e p.t = p.a := by
  have h : dot p.e p.a = 0 := by
    rw [← p.orth]
    unfold dot
    ring
  rw [t,triple_cross,h,dot_unit p.he,one_smul,zero_smul,sub_zero]

def Plane.axis (p : Plane) (φ : ℝ) : Vector := Real.cos φ • p.a + Real.sin φ • p.e

theorem Plane.unit (p : Plane) (φ : ℝ) : Direction (p.axis φ) := by
  have h := p.orth
  have ha := p.ha
  have he := p.he
  unfold dot at h
  unfold Direction at *
  simp only [axis,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination (Real.cos φ)^2*ha + (Real.sin φ)^2*he +
    2 * Real.cos φ * Real.sin φ * h + Real.cos_sq_add_sin_sq φ

def Plane.z (p : Plane) (d : Axis) := project2 (axisValue p.a d) (axisValue p.e d)

def Plane.pair (p : Plane) (d f : Axis) := project2 (wedge p.a d f) (wedge p.e d f)

theorem Plane.rotation (p : Plane) (φ : ℝ) (d : Axis) :
    mix φ (p.z d) = axisValue (p.axis φ) d := by
  simp [mix,z,axisValue,axis]
  ring

theorem Plane.wedge_rotation (p : Plane) (φ : ℝ) (d f : Axis) :
    mix φ (p.pair d f) = wedge (p.axis φ) d f := by
  simp [mix,pair,wedge,axis]
  ring

theorem Plane.det (p : Plane) (d f : Axis) :
    p.z d * (axisValue p.t f:ℂ) - p.z f * (axisValue p.t d:ℂ) =
      Complex.I * p.pair d f := by
  apply Complex.ext <;> simp [z,pair]
  · rw [cross_det,p.at_cross]
    simp [wedge]
    ring
  rw [cross_det,p.et_cross]

end Readout
end Hubbard.Electron

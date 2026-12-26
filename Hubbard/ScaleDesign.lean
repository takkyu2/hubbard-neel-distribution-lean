module

public import Hubbard.TwoContractions

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}

/-- Fixed choices before choosing the last seed rank. -/
structure Design where
  goal : ℝ
  ceiling : ℝ
  m : ℝ
  h : ℝ
  C : ℝ
  t : ℝ
  F : Finset Plane
  decay : ℝ
  pos : 0 < m
  unit : m ≤ 1
  margin : 4*m ≤ goal
  narrow : 0 < h
  cone : h ≤ m^2/1000000
  clip : 8/m+1 ≤ C
  error : 0 < t
  small : t ≤ h*m/1000000
  lead : goal + 10000/m*t ≤ ceiling
  cover : Ample F h
  uniform : ∀ᶠ n : ℕ in atTop, UniformMesh m decay n 100

theorem design (hx : 0 < x) (hb : x < b) : ∃ Q : Design, Q.goal = x ∧ Q.ceiling = b := by
  let m := min (x/4) 1
  have hm : 0 < m := by unfold m;positivity
  have hu : m ≤ 1 := min_le_right _ _
  have hg : 4*m ≤ x := by linarith only [show m ≤ x/4 from min_le_left _ _]
  let h := m^2/1000000
  have hh : 0 < h := by unfold h;positivity
  obtain ⟨F,hF⟩ := finite_planes hh
  obtain ⟨σ,_,hs⟩ := uniform_mesh hm hu 100
  let t := min (h*m/1000000) ((b-x)/(10000/m))
  have ht : 0 < t := by have := sub_pos.mpr hb;unfold t;positivity
  have h₁ : t ≤ (b-x)/(10000/m) := min_le_right _ _
  have h₂ : x + 10000/m*t ≤ b := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₁]
  exact ⟨⟨x,b,m,h,8/m+1,t,F,σ,hm,hu,hg,hh,le_rfl,le_rfl,ht,min_le_left _ _,
    h₂,hF,hs⟩,rfl,rfl⟩

variable {Q : Design}

theorem Design.h_small (Q : Design) : Q.h ≤ 1/1000000 := by
  have h := pow_le_pow_left₀ Q.pos.le Q.unit 2
  linarith only [Q.cone,h]

theorem Design.cap (Q : Design) : Cone Q.m Q.h := by
  have he := mul_le_mul_of_nonneg_left Q.unit Q.pos.le
  exact ⟨Q.pos,by linarith only [Q.h_small],by linarith only [Q.cone,Q.pos,he]⟩

theorem Design.C_pos (Q : Design) : 0 < Q.C := by
  have := Q.pos
  exact lt_of_lt_of_le (by positivity) Q.clip

theorem Design.tiny (Q : Design) : Q.t ≤ Q.h/1000000 := by
  linarith only [Q.small,mul_le_mul_of_nonneg_left Q.unit Q.narrow.le]

theorem Design.goal_pos (Q : Design) : 0 < Q.goal := by linarith only [Q.pos,Q.margin]

end Hubbard.Compass.Scaling

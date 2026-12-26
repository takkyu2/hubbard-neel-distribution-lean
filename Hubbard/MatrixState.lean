module

public import Hubbard.Ordinary

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace

namespace Canonical
variable {o : Ordering X} {ρ Q B : Operator X} {v : Ket X}

/-- Full-space matrix whose range lies in the canonical sector. -/
structure MatrixState (o : Ordering X) (ρ : Operator X) : Prop where
  pos : ρ.PosSemidef
  half : (N o true + N o false)*ρ = (size X) • ρ

def value (ρ Q : Operator X) : ℝ := (ρ * Q).trace.re



theorem MatrixState.factor (h : MatrixState o ρ) :
    ∃ B : Operator X, ρ = B*Bᴴ ∧ ∀ i, Half o (B.col i) := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.pos.nonneg
  refine ⟨B,rfl,?_⟩
  let D := N o true + N o false - (size X) • (1 : Operator X)
  have hh : D*B*Bᴴ = 0 := by
    rw [Matrix.mul_assoc]
    unfold D
    rw [sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero]
    exact h.half
  have hz : (D*B)ᴴ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    rw [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,← Matrix.mul_assoc,hh,zero_mul])
  have hs : D*B = 0 := by simpa using congrArg Matrix.conjTranspose hz
  intro i
  have hi : D *ᵥ B.col i = 0 := by
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hs,Matrix.zero_mulVec]
  unfold D at hi
  rwa [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at hi

theorem value_factor (B Q : Operator X) :
    value (B*Bᴴ) Q = ∑ i, (ev (B.col i) Q).re := by
  rw [value,← Matrix.trace_mul_cycle Bᴴ Q B,Matrix.mul_assoc,Matrix.trace,Complex.re_sum]
  rfl

theorem mass_factor (B : Operator X) : (B*Bᴴ).trace.re = ∑ i, mass (B.col i) := by
  simpa only [value,mul_one,ev_one,Complex.ofReal_re] using value_factor B 1



variable {D : Operator X} {h a τ : ℝ}

def Bound (o : Ordering X) (Q D : Operator X) (h a τ : ℝ) : Prop :=
  ∀ {v : Ket X}, Half o v → mass v = 1 → h * |(ev v Q).re| ≤ a + τ*(ev v D).re

theorem Bound.scale (H : Bound o Q D h a τ) (hv : Half o v) :
    h * |(ev v Q).re| ≤ a*mass v + τ*(ev v D).re := by
  by_cases hz : v = 0
  · simp [hz,mass,ev]
  have hp := mass_pos hz
  obtain ⟨z,hn⟩ := normalize_wave v hp
  have he : Half o (z • v) := by
    rw [Half,Matrix.mulVec_smul,hv,smul_comm]
  have hx := H he hn
  rw [ev_scale,ev_scale,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,
    abs_mul,abs_of_nonneg (sq_nonneg _)] at hx
  rw [mass_smul] at hn
  have hm := mul_le_mul_of_nonneg_right hx hp.le
  rw [show h * (‖z‖^2 * |(ev v Q).re|)*mass v =
      h*|(ev v Q).re| * (‖z‖^2*mass v) by ring,hn,mul_one,
    add_mul, show τ*(‖z‖^2*(ev v D).re)*mass v =
      τ*(ev v D).re*(‖z‖^2*mass v) by ring,hn,mul_one] at hm
  exact hm

theorem Bound.positive (H : Bound o Q D h a τ) (hh : 0 ≤ h) (hp : MatrixState o ρ) :
    h * |value ρ Q| ≤ a*ρ.trace.re + τ*value ρ D := by
  obtain ⟨B,rfl,hB⟩ := hp.factor
  rw [mass_factor,value_factor,value_factor]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh) ?_
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => H.scale (hB i)


end Canonical
end Hubbard.Electron

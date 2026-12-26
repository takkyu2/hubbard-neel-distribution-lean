module

public import Hubbard.BranchView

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
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}
variable {Z : Finset X}
open Support
variable {r e t u : ℝ}
variable {H Q : Operator X}
variable {p q w : Stamp} {L R : Sheet I X}
variable {C : ℝ} {z : I → ℂ}
local notation "Γ" => globalSign X
variable {U V : I × Face → Operator X} {x : ℂ} {N : ℝ}
    {ℓ : Operator X →L[ℝ] ℝ}

/-- Data of the induction step at a single active region Y.
The unresolved product P is protected inside Z. -/
structure Exterior (Λ : Lattice X) (H : Operator X) (Y : Finset X)
    (I : Type) [Fintype I] where
  Z : Finset X
  apart : Disjoint Y Z
  P : Operator X
  safe : Protect (spinOrder X) Y P
  signH : Commute (globalSign X) H
  signP : Commute (globalSign X) P
  realH : cc H = H
  M : Submonoid (I → ℂ)
  z : I → ℂ
  a : ℝ
  weight : Room M z a
  ha : 0 < a
  C : ℝ
  hC : 0 < C
  p : Stamp
  q : Stamp
  previous : Estimate Λ H P Z p q C
  base : I → Operator X
  unit : ‖average z base‖ ≤ a*C
  ℓ : Operator X →L[ℝ] ℝ
  contract : ∀ A, ‖ℓ A‖ ≤ ‖A‖
  s : ℝ
  step : 0 < s

namespace Exterior

variable (D : Exterior Λ H Y I)

def size := D.a * D.C
def value := D.ℓ (average D.z D.base) / D.size
def gap := (1 + D.s^2/2 - D.value) / D.s

theorem size_pos : 0 < D.size := mul_pos D.ha D.hC

theorem upper : ∀ A, D.ℓ A ≤ ‖A‖ :=
  fun A => (le_abs_self _).trans (D.contract A)

theorem value_le : D.value ≤ 1 := by
  rw [value,div_le_iff₀ D.size_pos,one_mul]
  exact (D.upper _).trans D.unit

theorem gap_nonneg : 0 ≤ D.gap :=
  div_nonneg (by nlinarith [D.value_le]) D.step.le

abbrev Free := Ribbon Λ H D.P D.M (Y ∪ D.Z)

abbrev Segment := Reached Λ H D.P (expand D.M) D.Z

abbrev eval (x : ℂ) (U V : I × Face → Operator X) :=
  observe D.z x D.size D.ℓ U V

variable {D}

theorem compose (hu : D.Segment p q U) (hv : D.Segment q w V) :
    D.Segment p w (U*V) := hu.join hv D.signH D.signP

theorem develop (h : D.Free p q L) {A : Operator X} (ha : Admissible (spinOrder X) Y A) :
    D.Segment p q (developed L A) := (h.develop ha D.apart).reached

theorem unmarked (h : D.Free p q L) : D.Segment p q (developed L 0) :=
  develop h (no_penalty ..)

theorem estimate (hu : D.Segment D.p D.q U) (b : Face) :
    ‖average D.z (fun i => U (i,b))‖ ≤ D.size :=
  Estimate.select D.previous D.ha D.weight hu b

theorem patch_bound (hu : D.Segment D.p p U) (hv : D.Segment p D.q V)
    (hx : ‖x‖ ≤ 1) (ha : Patch (spinOrder X) Λ Y A) :
    ‖D.eval x U V A‖ ≤ 1 := by
  have hd := distant_patch ha D.apart
  refine observe_bound hx D.size_pos D.contract ?_ ?_
  · exact estimate (compose (compose hu (.event (.patch ha) hd)) hv) (some true)
  · exact estimate (compose (compose hu (.event (.patch_cc ha) hd.cc)) hv) (some false)

theorem circuit_bound (hu : D.Segment D.p p U) (hv : D.Segment p D.q V)
    (hx : ‖x‖ ≤ 1) (ha : Charge.Circuit (spinOrder X) Λ Y d A) :
    ‖D.eval x U V A‖ ≤ 1 := patch_bound hu hv hx ha.patch

theorem spend_bound (hu : D.Segment D.p p U) (hv : D.Segment p D.q V)
    (hx : ‖x‖ ≤ 1) (ha : Spend (spinOrder X) Λ Y d A a) :
    ‖D.eval x U V A‖ ≤ a := by
  obtain ⟨J,_,T,b,ht,hb,rfl⟩ := ha
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hb)
  obtain ⟨k,_,hk⟩ := ht j
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (circuit_bound hu hv hx hk)

theorem full_bound (h : D.Segment D.p D.q U) (hx : ‖x‖ ≤ 1)
    (hb : (fun i => U (i,none)) = D.base) : ‖view D.z x D.size D.ℓ U‖ ≤ D.gap := by
  have hp (r : ℝ) (hr : r^2 = D.s^2) :
      ‖average (enlarge r x D.z) U‖ ≤ D.size * (1+D.s^2/2) := by
    have hu : 0 < D.a * (1 + r^2/2) := mul_pos D.ha (by positivity)
    refine (Estimate.reached D.previous hu (D.weight.grow r hx) h).trans_eq ?_
    rw [hr,Exterior.size,mul_right_comm]
  have hs := enlarged_direction D.z x U D.ℓ D.upper D.step hp
  rw [hb] at hs
  rw [view_apply,norm_div,Real.norm_of_nonneg D.size_pos.le]
  refine (div_le_div_of_nonneg_right hs D.size_pos.le).trans_eq ?_
  rw [gap,value]
  have h1 := D.size_pos.ne'
  have h2 := D.step.ne'
  field_simp

theorem scalar_bound (hu : D.Segment D.p p U) (hv : D.Segment p D.q V)
    (hb : (fun i => (U*V) (i,none)) = D.base)
    (hx : ‖x‖ ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ‖D.eval x U V (y • 1)‖ ≤ D.gap := by
  rw [eval,observe_scalar]
  exact full_bound (compose hu hv) (by
    rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy) hb

end Exterior

end Branch
end Record
end Hubbard.Electron

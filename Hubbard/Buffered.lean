module

public import Hubbard.Ribbon
public import Hubbard.BranchAverage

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

theorem Ribbon.physical (hg : (generator Λ r 1 e).PosSemidef)
    (h : Ribbon Λ (Current.shifted Λ (spinOrder X) r 1 e) 1 M Y p q L) :
    Physical Λ M (readout L) := by
  induction h with
  | @wait p q ht _ F hf =>
    unfold readout hold
    simp only [add_zero]
    exact Physical.heat hg (sub_nonneg.mpr ht) hf
  | event h _ => exact h.physical
  | pivot => exact .one
  | join _ _ g k => exact g.mul k

/-- Induction invariant for an unresolved central product. -/
def Estimate (Λ : Lattice X) (H P : Operator X) (Y : Finset X)
    (p q : Stamp) (C : ℝ) :=
  ∀ {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {z : I → ℂ} {a : ℝ} {L : Sheet I X},
    0 < a → Room M z a → Ribbon Λ H P M Y p q L → ‖average z (readout L)‖ ≤ a*C

variable {C : ℝ}

theorem Estimate.base (Y : Finset X) (p q : Stamp) (hg : (generator Λ r 1 e).PosSemidef) :
    Estimate Λ (Current.shifted Λ (spinOrder X) r 1 e) 1 Y p q 1 := by
  intro I _ M z a L ha hb h
  rw [mul_one,average_apply]
  exact hb.contract ha (h.physical hg)

theorem Estimate.sandwich (h : Estimate Λ H P Y (-a,false) (b,true) C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖heat H a * P * heat H b‖ ≤ C := by
  let M₀ : Submonoid (Unit → ℂ) := ⊥
  have hx : Room M₀ 1 1 := by
    intro v hv
    have he : v = 1 := Submonoid.mem_bot.mp hv
    simp [he]
  have hl : Ribbon Λ H P M₀ Y (-a,false) prior (hold H 0 a) := by
    simpa [prior] using (Ribbon.wait (Λ:=Λ) (H:=H) (P:=P) (M:=M₀) (Y:=Y)
      (p:=(-a,false)) (q:=prior) (by simpa [prior] using ha) rfl Permitted.none)
  have hr : Ribbon Λ H P M₀ Y past (b,true) (hold H 0 b) := by
    simpa [past] using (Ribbon.wait (Λ:=Λ) (H:=H) (P:=P) (M:=M₀) (Y:=Y)
      (p:=past) (q:=(b,true)) hb rfl Permitted.none)
  simpa [average_apply,readout,hold,put] using
    h zero_lt_one hx ((hl.join .pivot).join hr)

theorem Estimate.raise (h : Estimate Λ H P Y p q C) {D : ℝ} (hcd : C ≤ D) :
    Estimate Λ H P Y p q D :=
  fun ha hz hL => (h ha hz hL).trans (mul_le_mul_of_nonneg_left hcd ha.le)

end Branch
end Record
end Hubbard.Electron

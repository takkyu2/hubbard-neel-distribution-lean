module

public import Hubbard.ShortSum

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
namespace Exterior
variable {D : Exterior Λ H Y I}
open Set
variable {l m : ℝ → Sheet I X} {A₀ A₁ : Operator X}
    {g : ℝ → Operator X} {s : ℝ}
variable {T : ℝ} {W : Operator X →L[ℝ] ℝ}

theorem entry_limit {u : ℕ → Operator X} {v : ℕ → ℝ}
    (h : ∀ n, Entry Λ (u n) (v n)) (hu : Tendsto u atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 a)) :
    Entry Λ A a := by
  intro I f M
  refine Safe.limit (fun n => h n I f M) ?_ hv
  apply tendsto_pi_nhds.mpr
  intro i
  exact (hu.const_mul (shiba Λ (spinOrder X))ᴴᴴ).mul_const (shiba Λ (spinOrder X))ᴴ

theorem entry_part (hx : ‖x‖ ≤ 1) (h : Spend (spinOrder X) Λ Y d A a) (ha : 0 ≤ a) :
    Entry Λ (part x A) a := by
  refine (((Entry.spend h).smul x).add
    ((Entry.spend (conjugate_spend h)).smul (conj x)) |>.smul (Complex.I/2)).mono ?_
  rw [norm_div,Complex.norm_I,Complex.norm_ofNat,Complex.norm_conj]
  linarith [mul_le_of_le_one_left ha hx]

theorem ShortSum.entry (h : ShortSum Λ Y d A a) : Entry Λ A (a * 2^d) := by
  induction h with
  | word hx hw hn hu hv =>
    have hp := (((Charge.Circuit.mask hu).spend.mul (travel_current (o:=spinOrder X) hw)).mul
      (Charge.Circuit.mask hv).spend)
    simp only [Nat.zero_add,Nat.add_zero,one_mul,mul_one] at hp
    rw [one_mul]
    exact (entry_part hx hp (by positivity)).mono (pow_le_pow_right₀ (by norm_num) hn)
  | zero =>
    simpa only [zero_mul,abs_zero,zero_smul] using
      (Entry.one (Λ:=Λ)).rsmul 0
  | add _ _ ih ig => rw [add_mul];exact ih.add ig
  | scale _ r ih => rw [mul_assoc];exact ih.rsmul r
  | raise _ hab ih => exact ih.mono (mul_le_mul_of_nonneg_right hab (by positivity))
  | limit _ ht hc ih => exact entry_limit ih ht (hc.mul_const _)

end Exterior

end Branch
end Record
end Hubbard.Electron

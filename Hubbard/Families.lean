module

public import Hubbard.Monomial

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

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]

def overhead (H n : ℕ) (t τ : ℝ) : ℝ :=
  2 + 2^n * ((4/t)^H * (4:ℝ)^H) / τ^(2*H)

def remainder (H n : ℕ) (t r d τ : ℝ) : ℝ :=
  (4/t)^H * 4^H * 2^(2*H) / r^(2*H) * (2*τ/d)^n

variable {t τ r d : ℝ} {k N H n : ℕ}

theorem power_le (ht : 0 < t) (ht' : t ≤ 1) (hk : k ≤ H) :
    (4/t)^k ≤ (4/t)^H := by
  apply pow_le_pow_right₀ _ hk
  rw [le_div_iff₀ ht]
  linarith

theorem rate_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hn : N ≤ H) (hk : k ≤ H) :
    x^(2*H) ≤ x^(N+k) := by
  apply pow_le_pow_of_le_one hx hx'
  omega

theorem overhead_bound (ht : 0 < t) (ht' : t ≤ 1)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hN : N ≤ H) (hk : k ≤ H) :
    2 + expense N k n 1 τ ((4/t)^k) ≤ overhead H n t τ := by
  unfold overhead expense
  rw [div_one,div_mul_eq_mul_div]
  have hp := power_le ht ht' hk
  have hl := rate_lower hτ.le hτ' hN hk
  gcongr
  norm_num

theorem remainder_bound (ht : 0 < t) (ht' : t ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hτ : 0 < τ) (hd : τ < d)
    (hN : N ≤ H) (hk : k ≤ H) :
    precision N k n 1 τ ((4/t)^k) r d ≤ remainder H n t r d τ := by
  have hd' := hτ.trans hd
  unfold precision remainder
  rw [div_one]
  have hp := power_le ht ht' hk
  have hl := rate_lower hr.le hr' hN hk
  gcongr <;> norm_num

variable {L : ℕ} (he : Even (L+3)) (e : ℝ)
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)

theorem access_atom (par : MeshBounds t 1 τ r d H n)
    (ht : 0 < t) (ht' : t ≤ 1) (hr' : r ≤ 1) (hτ' : τ ≤ 1)
    {Y : Finset (Site L)} {a : ℕ} {x y : Site L} {l : List (Site L)}
    (hw : Current.Walk Λ Y x y a)
    (hs : ∀ i ∈ l, i ∈ Y ∧ i ≠ x ∧ i ≠ y) (hN : 4*a+1+l.length ≤ H) :
    Accessible Λ t 1 e τ (H*n) Y (monomial ω x y l)
      (overhead H n t τ) (remainder H n t r d τ) :=
  (monomial_test he t 1 e par ht hw hs hN).widen
    (overhead_bound ht ht' par.step hτ' hN (by omega))
    (remainder_bound ht ht' par.radius hr' par.step par.increment hN (by omega))

def FamilyCost (G : Lattice X) (Y : Finset X) (H : ℕ) (A : ℝ) (P : Operator X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x y : I → X) (a : I → ℕ) (l : I → List X) (c : I → ℝ),
    (∀ i, Current.Walk G Y (x i) (y i) (a i)) ∧
    (∀ i, ∀ z ∈ l i, z ∈ Y ∧ z ≠ x i ∧ z ≠ y i) ∧
    (∀ i, 4*a i+1+(l i).length ≤ H) ∧ ∑ i, |c i| ≤ A ∧
    (∑ i, (c i:ℂ) • monomial (spinOrder X) (x i) (y i) (l i)) = P

theorem family (par : MeshBounds t 1 τ r d H n)
    (ht : 0 < t) (ht' : t ≤ 1) (hr' : r ≤ 1) (hτ' : τ ≤ 1)
    {Y : Finset (Site L)} {P : Operator (Site L)} {A : ℝ}
    (hf : FamilyCost Λ Y H A P) :
    Accessible Λ t 1 e τ (H*n) Y P
      (A*overhead H n t τ) (A*remainder H n t r d τ) := by
  obtain ⟨J,_,x,y,a,l,c,hw,hs,hN,hc,rfl⟩ := hf
  have hv := par.step
  have hd := hv.trans par.increment
  have hr := par.radius
  apply (Accessible.sum (fun i => access_atom he e par ht ht' hr' hτ'
    (hw i) (hs i) (hN i)) c).widen
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hc (by unfold overhead; positivity)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hc (by unfold remainder; positivity)

end Cube
end Record
end Hubbard.Electron

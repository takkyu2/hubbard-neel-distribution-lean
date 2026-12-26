module

public import Hubbard.Tape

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
open Circuit
variable {L m : ℕ} {he : Even (L+3)} {Y : Finset (Site L)}
  {A B : Family (m:=m) (Site L)} {q r : ℝ}

theorem Tested.sub (h : Tested he Y A q) (g : Tested he Y B r) :
    Tested he Y (A-B) (q+r) := by
  intro φ b hb hp
  rw [map_sub,mul_add]
  exact (norm_sub_le ..).trans (add_le_add (h φ b hb hp) (g φ b hb hp))

theorem Tested.smul (h : Tested he Y A q) (z : ℂ) :
    Tested he Y (z • A) (‖z‖*q) := by
  intro φ b hb hp
  rw [map_smul,norm_smul]
  exact (mul_le_mul_of_nonneg_left (h φ b hb hp) (norm_nonneg _)).trans_eq (by ring)

theorem Tested.sum {I : Type} [Fintype I] {T : I → Family (m:=m) (Site L)} {p : I → ℝ}
    (h : ∀ i, Tested he Y (T i) (p i)) :
    Tested he Y (∑ i, T i) (∑ i, p i) := by
  intro φ b hb hp
  rw [map_sum,Finset.mul_sum]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => h i φ b hb hp)

def sampleAt (s : Signs (Site L) m) :
    Family (m:=m) (Site L) →L[ℂ] Operator (Site L) := ContinuousLinearMap.proj s

theorem Tested.bound (h : Tested he Y A q) (s : Signs (Site L) m) : ‖A s‖ ≤ q := by
  refine (h (sampleAt s) 1 zero_le_one ?_).trans_eq (one_mul _)
  intro n X _
  exact (norm_le_pi_norm X s).trans (le_mul_of_one_le_left (norm_nonneg _)
    (by rw [one_mul]; exact one_le_pow₀ (by norm_num)))

theorem Tested.tail (h : Tested he Y A q) {n : ℕ} {s r : Signs (Site L) m}
    (hs : Agree (Halo.grow Y n) s r) :
    ‖A s - A r‖ ≤ 2/(8:ℝ)^n*q := by
  refine h (sampleAt s - sampleAt r) _ (by positivity : 0 ≤ 2/(8:ℝ)^n) ?_
  intro j X hx
  change ‖X s - X r‖ ≤ _
  by_cases hj : j ≤ n
  · obtain ⟨T,_,_,ht,hr,_⟩ := hx
    rw [hr s r (fun i hi => hs i (Halo.grow_mono Y hj (ht hi))),sub_self,norm_zero]
    positivity
  have hp : (8:ℝ)^n ≤ 8^j := pow_le_pow_right₀ (by norm_num) (le_of_not_ge hj)
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_le_pi_norm X s) (norm_le_pi_norm X r)).trans
  rw [← two_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

theorem Tested.nonneg (h : Tested he Y A q) : 0 ≤ q :=
  (norm_nonneg _).trans (h.bound 1)

end Cube
end Record
end Hubbard.Electron

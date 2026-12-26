module

public import Hubbard.NearSizes

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Weave
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal Trig
variable {m n j k l d h r L H : ℕ} {σ c ρ ε b a u e : ℝ}
open Real
variable {P Q v x y z : ℝ}

theorem Between.place (hj : Between n j) (h : Large n) {s : Signal.Index}
    (hs : s.1 ≤ 1 ∧ s.2 ≤ 1) (hL : side n ≤ L+3) :
    Placed L (model j) s (side n) (reach n) (density n) := by
  have hw := hj.width h
  have hm := h.reach_le.trans (Nat.pow_le_pow_right h.one (by norm_num : 99 ≤ 169))
  have hr : (model j).step+1 ≤ reach n := Nat.add_le_add_right (Nat.pow_le_pow_left hj.2 98) _
  have h₀ : 1 ≤ n^169 := one_le_pow₀ h.one
  have hl : 200*n^169 ≤ side n := by
    rw [side,show n^170 = n*n^169 by ring]
    exact Nat.mul_le_mul_right _ h.hundred
  refine ⟨?_,?_,by omega,?_,hr⟩
  · unfold Packed
    omega
  · exact one_le_pow₀ (hj.large h).one
  simp only [density,model,Nat.cast_pow]
  exact one_div_le_one_div_of_le (by have := h.real;positivity)
    (by gcongr;exact hj.1)

def logSize (n : ℕ) (x : ℝ) := (n:ℝ)^100 ≤ x ∧ x ≤ (n:ℝ)^101

theorem logSize.large (hx : logSize n x) (h : Large n) : 1 ≤ x :=
  (one_le_pow₀ h.real_one).trans hx.1

theorem logSize.phase (hx : logSize n x) (h : Large n) :
    density n * (n:ℝ)^109 ≤ x^((-86:ℝ)/100) := by
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num) h.real
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num) (hx.large h)
  apply le_trans _ (Real.rpow_le_rpow_of_nonpos hx' hx.2 (by norm_num))
  rw [← Real.rpow_natCast_mul hn.le]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le h.real_one
    (show -(87:ℝ) ≤ (101:ℕ)*((-86:ℝ)/100) by norm_num))
  rw [Real.rpow_neg hn.le,show (n:ℝ)^(87:ℝ) = (n:ℝ)^87 by norm_cast]
  unfold density
  apply le_of_eq
  field_simp
  <;> ring

theorem logSize.total (hx : logSize n x) :
    (n:ℝ)^109 ≤ x^((109:ℝ)/100) := by
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hx.1 (by norm_num : (0:ℝ) ≤ 109/100))
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

theorem logSize.path (hx : logSize n x) (h : Large n) :
    (pathSize n:ℝ) ≤ x^((99:ℝ)/100) := by
  have hh : (pathSize n:ℝ) ≤ (n:ℝ)^99 := by exact_mod_cast h.paths
  apply hh.trans
  apply le_trans _ (Real.rpow_le_rpow (by positivity) hx.1 (by norm_num : (0:ℝ) ≤ 99/100))
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num

end Hubbard.Weave

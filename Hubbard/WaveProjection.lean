module

public import Hubbard.Envelope

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}


def wave (k : ℤ) (t : ℝ) : ℂ := exp ((k:ℂ) * (t*I))

@[simp] theorem wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave]

@[simp] theorem norm_wave (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  simpa [wave,mul_assoc] using norm_exp_ofReal_mul_I ((k:ℝ)*t)

theorem wave_add (k l : ℤ) (t : ℝ) : wave (k+l) t = wave k t * wave l t := by
  simp [wave,add_mul,exp_add]

theorem wave_shift (k : ℤ) (x y : ℝ) : wave k (x+y) = wave k x * wave k y := by
  simp [wave,add_mul,mul_add,exp_add]

def node (N i : ℕ) : ℝ := 2 * Real.pi * i / N

theorem wave_node (k : ℤ) (N i : ℕ) :
    wave k (node N i) = (exp (2 * Real.pi * I / N) ^ k) ^ i := by
  rw [wave,← exp_int_mul,← exp_nat_mul,node]
  push_cast
  congr 1
  ring

theorem wave_sum (h : k.natAbs < N) :
    ∑ i ∈ range N, wave k (node N i) = if k = 0 then (N:ℂ) else 0 := by
  by_cases h0 : k = 0
  · simp [h0]
  have hN := isPrimitiveRoot_exp N (by omega)
  have hk : exp (2 * Real.pi * I / N) ^ k ≠ 1 := by
    rw [Ne,hN.zpow_eq_one_iff_dvd]
    exact fun ha => h0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha (by simpa))
  simp only [h0,↓reduceIte,wave_node]
  rw [geom_sum_eq hk,← zpow_natCast,← zpow_mul,Int.mul_comm,zpow_mul,zpow_natCast,
    hN.pow_eq_one,one_zpow,sub_self,zero_div]

variable {s : Finset ℤ} {c : ℤ → ℂ}

/-- Projection onto a frequency by a finite average over roots of unity. -/
theorem project (hk : k ∈ s) (hN : ∀ j ∈ s, (j-k).natAbs < N) :
    (∑ i ∈ range N, (∑ j ∈ s, c j * wave j (node N i)) * wave (-k) (node N i)) =
    c k * (N:ℂ) := by
  simp only [sum_mul,mul_assoc,← wave_add,← sub_eq_add_neg]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_congr (s₂:=s) (g:=fun j => if j = k then c j * N else 0) rfl (by
    intro j hj
    simp [wave_sum (hN j hj),sub_eq_zero,mul_ite])]
  simp [hk]

theorem coeff_bound (hk : k ∈ s)
    (h : ∀ t : ℝ, ‖∑ j ∈ s, c j * wave j t‖ ≤ M) : ‖c k‖ ≤ M := by
  let N := s.sup (fun j => (j-k).natAbs) + 1
  have hN (j) (hj : j ∈ s) : (j-k).natAbs < N :=
    Nat.lt_succ_of_le (le_sup (f:=fun j => (j-k).natAbs) hj)
  have hz : 0 < (N:ℝ) := by unfold N;positivity
  apply le_of_mul_le_mul_right _ hz
  rw [← norm_natCast (α:=ℂ) N,← norm_mul,← project hk hN]
  refine le_trans (norm_sum_le _ _) ?_
  simp only [norm_mul,norm_wave,mul_one,norm_natCast]
  exact (sum_le_sum (s:=range N) (fun i _ => h (node N i))).trans_eq
    (by simp [mul_comm])

end Hubbard.Trig

module

public import Hubbard.Parity
public import Hubbard.Current

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

def count (X : Type) [Fintype X] : Operator X := ∑ i : X, bad i

def atomic (X : Type) [Fintype X] : Operator X := (1/2:ℂ) • count X

def Level (A : Operator X) (k : ℤ) := bracket (count X) A = (k:ℂ) • A

variable {A B : Operator X} {k l : ℤ}

theorem Level.adjoint (h : Level A k) : Level Aᴴ (-k) := by
  have hc : (count X)ᴴ = count X := by simp [count,Matrix.conjTranspose_sum,bad_adj]
  have hh := congrArg Matrix.conjTranspose h
  simp only [bracket,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hc,
    Matrix.conjTranspose_smul,Complex.star_def,map_intCast] at hh
  rw [Level,bracket,Int.cast_neg,neg_smul,← hh,neg_sub]

theorem Level.comm (h : Level A k) (g : Level B l) : Level (bracket A B) (k+l) := by
  have he : bracket (count X) (bracket A B) =
      bracket (bracket (count X) A) B + bracket A (bracket (count X) B) := by
    unfold bracket;noncomm_ring
  rw [Level,he,h,g,Current.left_smul,bracket_smul,Int.cast_add,add_smul]

theorem Level.energy (h : Level A k) :
    bracket (atomic X) A = ((k:ℂ)/2) • A := by
  rw [atomic,Current.left_smul,h,smul_smul];congr 1;ring

theorem Level.step (h : Level A k) (g : Level B l) (hk : Even k) (hl : Odd l) :
    Level (bracket A B) (k+l) ∧ Odd (k+l) := ⟨h.comm g,hk.add_odd hl⟩

theorem odd_gap (h : Odd k) : 1/2 ≤ |(k:ℝ)/2| := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have h0 : k ≠ 0 := by obtain ⟨n,rfl⟩ := h;omega
  rcases lt_or_gt_of_ne h0 with g|g
  · exact (show 1 ≤ -(k:ℝ) by exact_mod_cast (show 1 ≤ -k by omega)).trans (neg_le_abs _)
  exact (show 1 ≤ (k:ℝ) by exact_mod_cast (show 1 ≤ k by omega)).trans (le_abs_self _)

def flipOne (i : X) := c o (i,true) true + c o (i,true) false

def lower (i : X) := flipOne o i * bad i

theorem flip_sq (i : X) : flipOne o i * flipOne o i = 1 := by
  rw [flipOne,add_mul,mul_add,mul_add,c_nil,c_nil,zero_add,add_zero,car,ite_eq_left (by simp)]

theorem flip_adj (i : X) : (flipOne o i)ᴴ = flipOne o i := by
  simp [flipOne,c_adj,add_comm]

theorem lower_sq (i : X) : (lower o i)ᴴ * lower o i = bad i := by
  rw [lower,Matrix.conjTranspose_mul,bad_adj,flip_adj,← mul_assoc,mul_assoc (bad i),flip_sq,
    mul_one,bad_sq]

theorem lower_bad (i : X) : bad i * lower o i = 0 := by
  rw [lower,flipOne,← mul_assoc,mul_add,bad_flip,bad_flip,add_mul,
    mul_assoc,mul_assoc,good_bad,mul_zero,mul_zero,add_zero]

theorem lower_level (i : X) : Level (lower o i) (-1) := by
  rw [Level,count,sum_bracket,Finset.sum_eq_single i]
  · rw [bracket,lower_bad,zero_sub,Int.cast_neg,Int.cast_one,neg_smul,one_smul]
    rw [lower,mul_assoc,bad_sq]
  · intro j _ hji
    have h : Commute (bad j) (lower o i) :=
      ((bad_away o hji true true).add_right (bad_away o hji true false)).mul_right (bad_comm j i)
    exact sub_eq_zero.mpr h
  · simp

theorem lower_norm (i : X) : ‖lower o i‖ ≤ 1 := by
  have h : ‖(lower o i)ᴴ * lower o i‖ ≤ 1 := by
    rw [lower_sq]
    exact Bound.proj (bad_adj i) (bad_sq i)
  rw [show (lower o i)ᴴ = star (lower o i) by rfl,CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg (lower o i)]

end Charge
end Hubbard.Electron

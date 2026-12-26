module

public import Hubbard.SourceGate

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

def free (i j : M) (s : ℝ) := (1 : Op M) + (s : ℂ) • (c o i true * c o j false)

def move (i j : M) (s : ℝ) (X : Op M) := free o i j s * X * free o j i s

def shift (i j : M) (s : ℝ) (q : M → ℂ) := q + ((s:ℂ)*q i) • point j

theorem ann_free (i j : M) (s : ℝ) (q : M → ℂ) :
    annihilate o q * free o i j s = free o i j s * annihilate o (shift i j s q) := by
  rw [free,shift,ann_add,ann_smul,ann_point,mul_add,Matrix.mul_smul,← mul_assoc,
    eq_sub_of_add_eq (ann_up ..),sub_mul,Matrix.smul_mul,one_mul,mul_assoc,ann_down]
  simp only [mul_one,add_mul,one_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    mul_assoc,c_nil,mul_zero,smul_zero,add_zero,mul_neg,sub_neg_eq_add,smul_add,mul_smul]
  abel

theorem move_head (i j : M) (s : ℝ) (X : Op M) : headVal (move o i j s X) = headVal X := by
  rw [move,free,free,mul_add,mul_one,Matrix.mul_smul,← mul_assoc _ (c o j true)]
  change headVal (free o i j s * X) + (s:ℂ)*headVal (_*c o i false) = _
  rw [head_down,mul_zero,add_zero,free,add_mul,one_mul,Matrix.smul_mul,mul_assoc]
  change headVal X + (s:ℂ)*headVal (c o i true*_) = _
  rw [head_up,mul_zero,add_zero]

omit [Fintype M] in
theorem shift_ne (i j : M) {s : ℝ} (hs : 1+s ≠ 0) (hq : q ≠ 0) :
    shift i j s q ≠ 0 := by
  intro he
  have hi := congrFun he i
  rw [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  have ht : q i = 0 := by
    by_cases h : i = j
    · subst j
      rw [point_self,mul_one,← one_add_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hs)
    simpa [point,Pi.single_eq_of_ne h] using hi
  simp [shift,ht,hq] at he

theorem pairing_shift (i j : M) (s : ℝ) (q p : M → ℂ) :
    pairing q (shift j i s p) = pairing (shift i j s q) p := by
  rw [shift,shift,pairing_left,pairing_right,map_mul,Complex.conj_ofReal]
  ring

variable {o}

theorem Upper.move (h : Upper o X) (i j : M) {s : ℝ} (hs : 1+s ≠ 0) :
    Upper o (move o i j s X) := by
  refine ⟨by rw [move_head];exact h.head,fun q => ?_⟩
  obtain ⟨p,hr,hp⟩ := h.graph (shift i j s q)
  refine ⟨shift j i s p,?_,fun hq => ?_⟩
  · rw [Rel,Transverse.move,← mul_assoc,← mul_assoc,ann_free,
      mul_assoc _ (annihilate o _),hr,← mul_assoc _ X, mul_assoc,ann_free]
    simp only [mul_assoc]
  rw [pairing_shift]
  exact hp (shift_ne _ _ hs hq)

end Transverse
end Hubbard

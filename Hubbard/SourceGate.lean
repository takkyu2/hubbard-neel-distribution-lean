module

public import Hubbard.FockGraph

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

def birth (i : M) (z : ℂ) (X : Op M) := X + z • (c o i true * X * c o i false)

def death (i : M) (w : ℂ) (X : Op M) := X - w • (c o i false * X * c o i true)

theorem birth_head (i : M) (z : ℂ) (X : Op M) : headVal (birth o i z X) = headVal X := by
  rw [birth,mul_assoc]
  change headVal X + z * headVal _ = _
  rw [head_up,mul_zero,add_zero]

variable {o}

theorem Rel.birth (hr : Rel o X q p) (i : M) (z : ℂ) :
    Rel o (birth o i z X) q (p + (z*q i) • point i) := by
  rw [Rel,ann_add,ann_smul,ann_point,Transverse.birth]
  rw [mul_add,Matrix.mul_smul,← mul_assoc,← mul_assoc,eq_sub_of_add_eq (ann_up ..)]
  simp only [sub_mul,Matrix.smul_mul,one_mul,mul_assoc,add_mul,mul_add,Matrix.mul_smul,
    c_nil,mul_zero,smul_zero,add_zero]
  rw [← mul_assoc (annihilate o q),hr,mul_assoc X (annihilate o p),ann_down]
  simp only [mul_neg,smul_add,mul_smul,sub_neg_eq_add]
  abel

theorem Rel.death (hr : Rel o X q p) (i : M) (w : ℂ) :
    Rel o (death o i w X) (q + (-(w*p i)) • point i) p := by
  rw [Rel,ann_add,ann_smul,ann_point,Transverse.death]
  have ht : annihilate o q * (c o i false * X * c o i true) =
      -(c o i false * X * (annihilate o p * c o i true)) := by
    rw [← mul_assoc,← mul_assoc,ann_down,neg_mul,neg_mul,mul_assoc _ (annihilate o q),hr]
    simp only [mul_assoc]
  rw [add_mul,Matrix.smul_mul,mul_sub,Matrix.mul_smul,ht,eq_sub_of_add_eq (ann_up ..),hr]
  simp only [Matrix.smul_mul,Matrix.mul_smul,mul_sub,sub_mul,← mul_assoc,c_nil,
    zero_mul,smul_zero,sub_zero,mul_one,smul_sub,neg_smul,smul_neg,mul_smul]
  abel

theorem pair_up (i : M) (p q : M → ℂ) (hz : 0 ≤ z.im) :
    (pairing q p).im ≤ (pairing q (p + (z*q i) • point i)).im := by
  rw [pairing_right,mul_assoc,Complex.mul_conj,Complex.add_im,Complex.im_mul_ofReal]
  exact le_add_of_nonneg_right (mul_nonneg hz (Complex.normSq_nonneg _))

theorem pair_down (i : M) (p q : M → ℂ) (hw : 0 ≤ w.im) :
    (pairing q p).im ≤ (pairing (q+ (-(w*p i)) • point i) p).im := by
  rw [pairing_left,map_neg,map_mul,neg_mul,mul_assoc,mul_comm (conj (p i)),
    Complex.mul_conj,Complex.add_im,Complex.neg_im,Complex.im_mul_ofReal,Complex.conj_im,
    neg_mul,neg_neg]
  exact le_add_of_nonneg_right (mul_nonneg hw (Complex.normSq_nonneg _))

theorem avoid_one (hz : 0 < z.im) (hw : 0 ≤ w.im) : 1-w*z ≠ 0 := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  intro he
  have hx : w = z⁻¹ := mul_right_cancel₀ hn ((sub_eq_zero.mp he).symm.trans (inv_mul_cancel₀ hn).symm)
  rw [hx,Complex.inv_im] at hw
  exact (div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr hn)).not_ge hw

theorem Upper.birth (h : Upper o X) (i : M) (hz : 0 ≤ z.im) :
    Upper o (birth o i z X) := by
  refine ⟨by rw [birth_head];exact h.head,fun q => ?_⟩
  obtain ⟨p,hr,hq⟩ := h.graph q
  exact ⟨_,hr.birth i z,fun hn => (hq hn).trans_le (pair_up i p q hz)⟩

theorem Rel.origin (o : Order M) (X : Op M) : Rel o X 0 0 := by
  simp [Rel,annihilate]

theorem Upper.death (h : Upper o X) (i : M) (hw : 0 ≤ w.im) :
    Upper o (death o i w X) := by
  obtain ⟨r,hr,hp⟩ := h.row i
  have hn := avoid_one hp hw
  constructor
  · have hu := hr.head i
    rw [ann_point] at hu
    change headVal X - w * headVal (c o i false * X * c o i true) ≠ 0
    rw [hu,← mul_assoc,← one_sub_mul]
    exact mul_ne_zero hn h.head
  intro q
  obtain ⟨p,hp,_⟩ := h.graph q
  let t := w * p i / (1-w*r i)
  have ht : t = w * (p+t • r) i := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have he : t*(1-w*r i) = w*p i := div_mul_cancel₀ _ hn
    linear_combination he
  have he := hp.add (hr.scale t)
  have hd := he.death i w
  rw [← ht,neg_smul,← sub_eq_add_neg,add_sub_cancel_right] at hd
  refine ⟨_,hd,fun hq => ?_⟩
  have hx : q+t • point i ≠ 0 := by
    intro hz
    rw [hz] at he
    rw [he.unique (Rel.origin o X) h.head,Pi.zero_apply,mul_zero] at ht
    simp [ht,hq] at hz
  have hu := (h.positive hx he).trans_le (pair_down i _ _ hw)
  rwa [← ht,neg_smul,← sub_eq_add_neg,add_sub_cancel_right] at hu

end Transverse
end Hubbard

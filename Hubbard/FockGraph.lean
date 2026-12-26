module

public import Hubbard.CAR

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

def vac (M : Type) : Config M := fun _ => false

def headVal (X : Op M) : ℂ := X (vac M) (vac M)

def annihilate (q : M → ℂ) : Op M := ∑ i, q i • c o i false

theorem col_down (i : M) (r : Config M) : c o i false r (vac M) = 0 := by
  have hh := c_action o i false (Pi.single (vac M) 1) r
  rw [Matrix.mulVec_single_one] at hh
  have he : Function.update r i true ≠ vac M :=
    fun e => by simpa [vac] using congrFun e i
  simpa [Matrix.col,Pi.single_eq_of_ne he] using hh

theorem row_up (i : M) (r : Config M) : c o i true (vac M) r = 0 := by
  have hh := c_action o i true (Pi.single r 1) (vac M)
  rw [Matrix.mulVec_single_one] at hh
  simpa [Matrix.col,vac] using hh

theorem head_up (i : M) (X : Op M) : headVal (c o i true * X) = 0 := by
  simp [headVal,Matrix.mul_apply,row_up]

theorem head_down (i : M) (X : Op M) : headVal (X*c o i false) = 0 := by
  simp [headVal,Matrix.mul_apply,col_down]

theorem head_ann (X : Op M) (p : M → ℂ) : headVal (X*annihilate o p) = 0 := by
  have he (r : Config M) : annihilate o p r (vac M) = 0 := by
    simp [annihilate,Matrix.sum_apply,col_down]
  simp [headVal,Matrix.mul_apply,he]

theorem ann_add (p q : M → ℂ) :
    annihilate o (p+q) = annihilate o p + annihilate o q := by
  simp only [annihilate,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem ann_smul (z : ℂ) (p : M → ℂ) :
    annihilate o (z • p) = z • annihilate o p := by
  simp only [annihilate,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

def point (i : M) : M → ℂ := Pi.single i 1

theorem ann_point (i : M) : annihilate o (point i) = c o i false := by
  simp [annihilate,point,Pi.single_apply,ite_smul]

theorem ann_up (p : M → ℂ) (i : M) :
    annihilate o p * c o i true + c o i true * annihilate o p = p i • (1 : Op M) := by
  unfold annihilate
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← Finset.sum_add_distrib,← smul_add,car,Bool.false_eq_true,ne_eq,not_false_eq_true,
    and_true,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem ann_down (p : M → ℂ) (i : M) :
    annihilate o p * c o i false = -(c o i false * annihilate o p) := by
  apply eq_neg_of_add_eq_zero_left
  unfold annihilate
  simp [Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib,← smul_add,car]

def Rel (X : Op M) (q p : M → ℂ) := annihilate o q * X = X * annihilate o p

variable {o}

theorem Rel.head (hr : Rel o X q p) (i : M) :
    headVal (annihilate o q * X * c o i true) = p i * headVal X := by
  rw [hr,mul_assoc,eq_sub_of_add_eq (ann_up ..),mul_sub,Matrix.mul_smul,
    mul_one,← mul_assoc]
  change _ - headVal (X*c o i true*annihilate o p) = _
  rw [head_ann,sub_zero]
  rfl

theorem Rel.unique (hr : Rel o X q p) {p' : M → ℂ} (hr' : Rel o X q p')
    (hv : headVal X ≠ 0) : p = p' := by
  funext i
  exact mul_right_cancel₀ hv ((hr.head i).symm.trans (hr'.head i))

theorem Rel.add {q' p' : M → ℂ} (hr : Rel o X q p) (hs : Rel o X q' p') :
    Rel o X (q+q') (p+p') := by
  rw [Rel,ann_add,ann_add,add_mul,mul_add,hr,hs]

theorem Rel.scale (hr : Rel o X q p) (z : ℂ) : Rel o X (z • q) (z • p) := by
  rw [Rel,ann_smul,ann_smul,Matrix.smul_mul,Matrix.mul_smul,hr]

def pairing (q p : M → ℂ) := star q ⬝ᵥ p

structure Upper (o : Order M) (X : Op M) : Prop where
  head : headVal X ≠ 0
  graph : ∀ q : M → ℂ, ∃ p, Rel o X q p ∧ (q ≠ 0 → 0 < (pairing q p).im)

omit [Fintype M] in
theorem point_ne (i : M) : point i ≠ 0 := fun he => by
  simpa [point] using congrFun he i

omit [Fintype M] in
@[simp] theorem point_self (i : M) : point i i = 1 := Pi.single_eq_same i 1

theorem pairing_right (q p : M → ℂ) (i : M) (z : ℂ) :
    pairing q (p+z • point i) = pairing q p + z * conj (q i) := by
  rw [pairing,pairing,dotProduct_add,dotProduct_smul]
  simp [point]

theorem pairing_left (q p : M → ℂ) (i : M) (z : ℂ) :
    pairing (q+z • point i) p = pairing q p + conj z * p i := by
  rw [pairing,pairing,star_add,add_dotProduct,star_smul,smul_dotProduct]
  simp [point]

theorem pairing_point (p : M → ℂ) (i : M) : pairing (point i) p = p i := by
  simp [pairing,point]

theorem Upper.positive (h : Upper o X) (hq : q ≠ 0) (hr : Rel o X q p) :
    0 < (pairing q p).im := by
  obtain ⟨p',hp',hh⟩ := h.graph q
  rw [hr.unique hp' h.head]
  exact hh hq

theorem Upper.row (h : Upper o X) (i : M) :
    ∃ p : M → ℂ, Rel o X (point i) p ∧ 0 < (p i).im := by
  obtain ⟨p,hp,he⟩ := h.graph (point i)
  exact ⟨p,hp,by simpa [pairing_point] using he (point_ne i)⟩

end Transverse
end Hubbard

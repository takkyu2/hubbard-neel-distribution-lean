module

public import Hubbard.Rayleigh

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open scoped ComplexOrder
variable {A B C E F G H J : Channel M}

theorem blend_mul (w : ℂ) (A B C : Channel M) :
    blend w A B * C = blend w (A*C) (B*C) := by
  simp only [blend,add_mul,smul_mul_assoc]

theorem mul_blend (w : ℂ) (A B C : Channel M) :
    A * blend w B C = blend w (A*B) (A*C) := by
  simp only [blend,mul_add,mul_smul_comm]

theorem blend_self (w : ℂ) (A : Channel M) : blend w A A = A := by
  rw [blend,← add_smul,sub_add_cancel,one_smul]

inductive Rising (o : Order M) : Channel M → Channel M → Prop where
  | step {A B : Channel M} (ha : Good o A) (hb : Good o B)
      (h : ∀ z : ℂ, 0 ≤ z.im → safe o (blend z A B)) : Rising o A B
  | trans {A B C : Channel M} (ab : Rising o A B) (bc : Rising o B C) : Rising o A C

variable {o}

theorem Good.idle (ha : Good o A) : Rising o A A :=
  .step ha ha fun z _ => by rw [blend_self];exact ha.avoids

theorem Rising.early (ab : Rising o A B) : Good o A := by
  induction ab with
  | step ha _ _ => exact ha
  | trans _ _ h _ => exact h

theorem Rising.late (ab : Rising o A B) : Good o B := by
  induction ab with
  | step _ hb _ => exact hb
  | trans _ _ _ h => exact h

theorem Rising.right (ab : Rising o A B) (hc : Good o C) : Rising o (A*C) (B*C) := by
  induction ab with
  | step ha hb h =>
    refine .step (ha.mul hc) (hb.mul hc) fun z hz => ?_
    rw [← blend_mul]
    exact (h z hz).mul hc.avoids
  | trans _ _ h k => exact h.trans k

theorem Rising.left (ab : Rising o A B) (hc : Good o C) : Rising o (C*A) (C*B) := by
  induction ab with
  | step ha hb h =>
    refine .step (hc.mul ha) (hc.mul hb) fun z hz => ?_
    rw [← mul_blend]
    exact hc.avoids.mul (h z hz)
  | trans _ _ h k => exact h.trans k

theorem Rising.mul (ab : Rising o A B) (ce : Rising o C E) : Rising o (A*C) (B*E) :=
  (ab.right ce.early).trans (ce.left ab.late)

theorem Rising.cross (ab : Rising o A B) (ce : Rising o C E) :
    cost (A*C) + cost (B*E) ≤ cost (A*E) + cost (B*C) := by
  induction ab with
  | trans _ _ h k => linarith
  | step ha hb h =>
    induction ce with
    | trans _ _ j k => linarith
    | step hc he j =>
      apply log_submodular (ha.mul hc) (ha.mul he) (hb.mul hc) (hb.mul he)
      intro t u ht hu
      rw [← mul_blend,← mul_blend,← blend_mul]
      exact (h _ ht).mul (j _ hu)

theorem blend_amp (P : Op M) (z r s : ℂ) :
    blend z (1 + r • amp P) (1 + s • amp P) =
      1 + (r+z*(s-r)) • amp P := by
  rw [blend,smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,
    one_smul,smul_smul,smul_smul,← add_smul]
  congr 2
  ring

theorem up_rising (o : Order M) (i : M) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    Rising o (up o i r) (up o i s) := by
  refine .step (good_up o i hr) (good_up o i (hr.trans hrs)) fun z hz => ?_
  rw [up,up,blend_amp]
  apply safe_up
  rw [← Complex.ofReal_sub,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_mul_ofReal]
  exact mul_nonneg hz (sub_nonneg.mpr hrs)

theorem down_rising (o : Order M) (i : M) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    Rising o (down o i s) (down o i r) := by
  refine .step (good_down o i (hr.trans hrs)) (good_down o i hr) fun z hz => ?_
  rw [down,down,blend_amp]
  apply safe_down
  rw [← Complex.ofReal_sub,Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_mul_ofReal]
  exact mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr hrs)

end Transverse
end Hubbard

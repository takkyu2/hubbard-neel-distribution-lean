module

public import Hubbard.EndpointSign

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

def liftSign (L : Sheet I X) (D : Operator X) : Sheet (I × Face) X :=
  fun p B => L p.1 (imageAt D p.2 + B)

omit [Fintype I] in
theorem Ribbon.lift (h : Ribbon Λ H P M (Y ∪ Z) p q L)
    {D : Operator X} (hd : Admissible (spinOrder X) Y D) (hy : Disjoint Y Z) :
    Ribbon Λ H P (expand M) Z p q (liftSign L D) := by
  induction h with
  | @wait p q ht he F hf =>
    have hdis : Disjoint (Y ∪ Z)ᶜ Y := by
      apply Finset.disjoint_left.mpr
      exact fun i h hi => Finset.mem_compl.mp h (Finset.mem_union_left _ hi)
    have hsub : (Y ∪ Z)ᶜ ∪ Y ⊆ Zᶜ := by
      intro i hi
      rw [Finset.mem_compl]
      rcases Finset.mem_union.mp hi with g|g
      · exact fun hh => Finset.mem_compl.mp g (Finset.mem_union_right _ hh)
      exact Finset.disjoint_left.mp hy g
    have hg := (hf.copy.add (permitted_image M hd) hdis).mono hsub
    convert Ribbon.wait (Λ:=Λ) (H:=H) (P:=P) ht he hg using 1
    funext i B
    simp only [liftSign,hold,Pi.add_apply,add_assoc]
  | event h hb => exact .event h (hb.mono Finset.subset_union_right)
  | pivot => exact .pivot
  | join _ _ il ir => exact il.join ir

theorem no_penalty (o : Ordering X) (Y : Finset X) : Admissible o Y 0 :=
  ⟨fun _ _ => 0,by simp,by simp [localField]⟩

theorem widen {D : Operator X} (hd : Admissible o Y D) (hs : Y ⊆ Z) : Admissible o Z D := by
  obtain ⟨w,hw,rfl⟩ := hd
  refine ⟨fun i a => if i ∈ Y then w i a else 0,?_,?_⟩
  · intro i _ a
    by_cases hi : i ∈ Y
    · simpa [hi] using hw i hi a
    simp [hi]
  rw [localField,localField]
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · exact Finset.sum_congr rfl fun i hi => by simp [hi]
  intro i _ hi
  simp [hi]

def developed (L : Sheet I X) (D : Operator X) : I × Face → Operator X :=
  fun p => L p.1 (imageAt D p.2)

omit [Fintype I] in
theorem Ribbon.develop (h : Ribbon Λ H P M (Y ∪ Z) p q L)
    {D : Operator X} (hd : Admissible (spinOrder X) Y D) (hy : Disjoint Y Z) :
    Sealed Λ H P (expand M) Z p q (developed L D) := by
  refine ⟨_,h.lift hd hy,?_⟩
  funext i
  simp [readout,liftSign,developed]

omit [Fintype I] in
theorem developed_mul (L R : Sheet I X) (D : Operator X) :
    developed (L*R) D = developed L D * developed R D := rfl

omit [Fintype I] in
theorem developed_zero (L : Sheet I X) : developed L 0 = fun p => L p.1 0 := by
  funext ⟨i,b⟩
  cases b with
  | none => rfl
  | some b => cases b <;> simp [developed,imageAt]

def select (b : Face) (z : I → ℂ) (p : I × Face) := if p.2 = b then z p.1 else 0

theorem average_select (b : Face) (z : I → ℂ) (F : I × Face → Operator X) :
    average (select b z) F = average z (fun i => F (i,b)) := by
  simp [average_apply,select,Fintype.sum_prod_type,ite_smul]

theorem Room.select (hz : Room M z a) (b : Face) : Room (expand M) (select b z) a := by
  rintro _ ⟨v,hv,x,hx,rfl⟩
  have hh : ‖face x b‖ ≤ 1 := by
    cases b with
    | none => simp [face]
    | some b => cases b <;> simpa [face] using hx
  have he : (∑ p, Branch.select b z p * tagged v x p) = (∑ i, z i * v i)*face x b := by
    simp [Branch.select,tagged,Fintype.sum_prod_type,ite_mul,Finset.sum_mul,mul_assoc]
  rw [he,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hh).trans (hz _ hv)

theorem Estimate.select (h : Estimate Λ H P Z p q C) (ha : 0 < a) (hz : Room M z a)
    {D : I × Face → Operator X} (hd : Reached Λ H P (expand M) Z p q D) (b : Face) :
    ‖average z (fun i => D (i,b))‖ ≤ a*C := by
  rw [← average_select]
  exact h.reached ha (hz.select b) hd

end Branch
end Record
end Hubbard.Electron

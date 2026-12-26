module

public import Hubbard.UpperSeed

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

theorem down_row (i : M) (X : Op M) (r s : Config M) (h : r i = false) :
    (c o i false * X) r s =
      wavePhase (before o i) r * X (Function.update r i true) s := by
  change (c o i false *ᵥ X.col s) r = _
  simpa [h,Matrix.col] using c_action o i false (X.col s) r

theorem up_col (i : M) (X : Op M) (r s : Config M) (h : s i = false) :
    (X * c o i true) r s =
      wavePhase (before o i) s * X r (Function.update s i true) := by
  have he := congrArg (fun z : ℂ => conj z) (down_row o i Xᴴ s r h)
  rw [← show (X * c o i true)ᴴ = c o i false * Xᴴ by simp [c_adj]] at he
  simpa [Matrix.conjTranspose_apply,(before_sign o i).wave.real] using he

theorem death_diag (i : M) (X : Op M) (r : Config M) (h : r i = false) :
    death o i (-1) X r r = X r r + X (Function.update r i true) (Function.update r i true) := by
  rw [death,neg_smul,one_smul,sub_neg_eq_add,Matrix.add_apply,up_col o i _ _ _ h,
    down_row o i _ _ _ h,← mul_assoc,(before_sign o i).wave r,one_mul]

def boxes (S : Finset M) := Finset.univ.filter (fun r : Config M => ∀ i, i ∉ S → r i = false)

def part (S : Finset M) (X : Op M) := ∑ r ∈ boxes S, X r r

@[simp] theorem boxes_mem (S : Finset M) (r : Config M) :
    r ∈ boxes S ↔ ∀ i, i ∉ S → r i = false := by simp [boxes]

theorem part_insert (i : M) (S : Finset M) (hi : i ∉ S) (X : Op M) :
    part S (death o i (-1) X) = part (insert i S) X := by
  have he : {r ∈ boxes (insert i S) | r i = false} = boxes S := by
    ext r
    simp only [Finset.mem_filter,boxes_mem,Finset.mem_insert,not_or]
    constructor
    · rintro ⟨h,hr⟩ j hj
      by_cases hji : j = i
      · rwa [hji]
      exact h j ⟨hji,hj⟩
    exact fun h => ⟨fun j hj => h j hj.2,h i hi⟩
  unfold part
  rw [← Finset.sum_filter_add_sum_filter_not (boxes (insert i S)) (fun r => r i = false),he]
  rw [Finset.sum_congr rfl (fun r hr => death_diag o i X r ((boxes_mem S r).mp hr i hi)),
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun r _ => Function.update r i true) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    simp only [Finset.mem_filter,boxes_mem,Finset.mem_insert,not_or,
      Function.update_self,reduceCtorEq,not_false_eq_true,and_true]
    intro j hj
    rw [Function.update_of_ne hj.1]
    exact (boxes_mem S r).mp hr j hj.2
  · intro r hr s hs hrs
    funext j
    by_cases h : j = i
    · rw [h,(boxes_mem S r).mp hr i hi,(boxes_mem S s).mp hs i hi]
    simpa [Function.update_of_ne h] using congrFun hrs j
  · intro s hs
    obtain ⟨hs,hs'⟩ := Finset.mem_filter.mp hs
    refine ⟨Function.update s i false,(boxes_mem ..).mpr ?_,?_⟩
    · intro j hj
      by_cases h : j = i
      · simp [h]
      rw [Function.update_of_ne h]
      exact (boxes_mem _ s).mp hs j (by simp [h,hj])
    · have he : s i = true := Bool.eq_true_of_not_eq_false hs'
      rw [Function.update_idem,← he,Function.update_eq_self]

variable {o}

theorem Upper.part (S : Finset M) (h : Upper o X) : Transverse.part S X ≠ 0 := by
  induction S using Finset.induction_on generalizing X with
  | empty =>
    have h0 : boxes (∅ : Finset M) = {vac M} := by
      ext r
      simp [funext_iff,vac]
    simpa only [Transverse.part,h0,Finset.sum_singleton,headVal] using h.head
  | @insert i S hi ih =>
    rw [← part_insert o i S hi]
    exact ih (h.death i (by simp))

theorem Upper.trace (h : Upper o X) : X.trace ≠ 0 := by
  have hu : boxes (Finset.univ : Finset M) = Finset.univ := by ext r; simp
  simpa [Transverse.part,hu,Matrix.trace] using h.part Finset.univ

end Transverse
end Hubbard

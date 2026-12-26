module

public import Hubbard.BranchFaces
public import Hubbard.Composite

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

open Signal Charge Charge.Mask
variable {o : Ordering X} {Y Z : Finset X} {D : Operator X}

omit [Fintype I] in
theorem Permitted.none : Permitted o M Y (0 : I → Operator X) := by
  refine ⟨fun _ => 1,fun _ => M.one_mem,fun _ _ => rfl,fun i => ?_⟩
  simp [penalty]

omit [Fintype I] in
theorem Permitted.mono (h : Permitted o M Y F) (hh : Y ⊆ Z) : Permitted o M Z F := by
  obtain ⟨w,hw,hs,hf⟩ := h
  exact ⟨w,hw,fun p hp => hs p (mt (@hh _) hp),hf⟩

omit [Fintype I] in
theorem Permitted.copy (h : Permitted o M Y F) :
    Permitted o (expand M) Y (fun p : I × Face => F p.1) := by
  obtain ⟨w,hw,hs,hf⟩ := h
  refine ⟨fun q p => w q p.1,fun q => expand.invariant (hw q),?_,fun p => hf p.1⟩
  intro q hq
  simp [hs q hq,Pi.one_def]

omit [Fintype I] in
theorem Permitted.add (h : Permitted o M Y F) (g : Permitted o M Z G) (hd : Disjoint Y Z) :
    Permitted o M (Y ∪ Z) (F + G) := by
  obtain ⟨w,hw,hs,hf⟩ := h
  obtain ⟨v,hv,ht,hg⟩ := g
  refine ⟨fun p => w p * v p,fun p => M.mul_mem (hw p) (hv p),?_,fun i => ?_⟩
  · intro p hp
    change w p * v p = 1
    rw [hs p (fun h => hp (Finset.mem_union_left _ h)),one_mul]
    exact ht p (fun h => hp (Finset.mem_union_right _ h))
  · rw [Pi.add_apply,hf,hg,penalty,penalty,penalty,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hh : p.1 ∈ Y
    · simp [ht p (Finset.disjoint_left.mp hd hh)]
    · simp [hs p hh]

theorem cc_penalty (o : Ordering X) (w : X × Bool → ℂ) :
    cc (penalty o w) = penalty o (fun p => conj (w p)) := by
  simp only [penalty,map_sum,cc_smul,map_sub,map_one,map_div₀,map_ofNat,Record.single,
    map_mul,n,cc_bilinear]

theorem penalty_one (o : Ordering X) : penalty o 1 = 0 := by simp [penalty]

theorem local_penalty (o : Ordering X) (Y : Finset X) (f : X → Bool → ℂ) :
    localField o Y f =
      penalty o (fun p => if p.1 ∈ Y then 1 - 2*f p.1 p.2 else 1) := by
  rw [penalty,Fintype.sum_prod_type]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ Y) ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Fintype.sum_bool,ite_eq_left hi]
    module
  · intro i _ hi
    simp [hi]

theorem penalty_exists (h : Admissible o Y D) :
    ∃ w : X × Bool → ℂ, (∀ p, ‖w p‖ ≤ 1) ∧ (∀ p, p.1 ∉ Y → w p = 1) ∧ D = penalty o w := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨_,?_,?_,local_penalty o Y f⟩
  · intro p
    by_cases hp : p.1 ∈ Y
    · simpa only [ite_eq_left hp] using hf _ hp p.2
    · simp [hp]
  · intro p hp
    exact ite_eq_right hp

def imageAt (D : Operator X) : Face → Operator X
  | none => 0
  | some true => D
  | some false => cc D

omit [Fintype I] in
theorem permitted_image (M : Submonoid (I → ℂ)) (h : Admissible o Y D) :
    Permitted o (expand M) Y (fun p : I × Face => imageAt D p.2) := by
  obtain ⟨w,hw,hs,rfl⟩ := penalty_exists h
  refine ⟨fun q p => face (w q) p.2,fun q => expand.entry M (hw q),?_,?_⟩
  · intro q hq
    simp [hs q hq,face_one,Pi.one_def]
  · rintro ⟨i,_|b⟩
    · exact (penalty_one o).symm
    · cases b
      · exact cc_penalty _ _
      · rfl

end Branch
end Record
end Hubbard.Electron

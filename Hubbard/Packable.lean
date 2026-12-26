module

public import Hubbard.Failures

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
namespace Hubbard
namespace Counts


variable {ι : Type} {I J : Finset ι} {P : Finset ι → Prop} {k m : ℕ}

def Packable (I : Finset ι) (P : Finset ι → Prop) (k : ℕ) : Prop :=
  ∀ J ⊆ I, ∀ m : ℕ, m*k ≤ J.card → ∃ A ⊆ J, A.card = m ∧ P A

theorem packable {R : ι → ι → Prop} [Std.Symm R] {B : ι → Finset ι}
    (hB : ∀ i ∈ I, (B i).card ≤ k) (hk : 0 < k)
    (hcover : ∀ i ∈ I, ∀ j ∈ I, j ∉ B i → j ≠ i ∧ R j i) :
    Packable I (fun A : Finset ι => (A : Set ι).Pairwise R) k := by
  intro J hJ m hm
  let T := J.powerset.filter (fun A : Finset ι => (A : Set ι).Pairwise R)
  have ht : T.Nonempty := ⟨∅,by simp [T]⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image T Finset.card ht
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hA
  have hAJ := Finset.mem_powerset.mp h₁
  have hu : J ⊆ A.biUnion B := by
    intro j hj
    by_contra h
    have he (i) (hi : i ∈ A) := hcover i (hJ (hAJ hi)) j (hJ hj)
      (fun hij => h (Finset.mem_biUnion.mpr ⟨i,hi,hij⟩))
    have hj' : j ∉ A := fun ha => (he j ha).1 rfl
    have hIa : insert j A ⊆ J := Finset.insert_subset hj hAJ
    have H : insert j A ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIa,by
      rw [Finset.coe_insert]
      exact h₂.insert_of_symm fun i hi _ => (he i hi).2⟩
    exact (Finset.card_lt_card (Finset.ssubset_insert hj')).not_ge (hmax _ H)
  have hv : m*k ≤ A.card*k := calc
    _ ≤ J.card := hm
    _ ≤ _ := Finset.card_le_card hu
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := by
      simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul A
        (fun i => (B i).card) k (fun i hi => hB i (hJ (hAJ hi)))
  obtain ⟨D,hD,hd⟩ := Finset.exists_subset_card_eq ((Nat.mul_le_mul_right_iff hk).mp hv)
  exact ⟨D,hD.trans hAJ,hd,h₂.mono (Finset.coe_subset.mpr hD)⟩

end Counts
end Hubbard

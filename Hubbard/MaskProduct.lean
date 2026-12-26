module

public import Hubbard.MaskTest

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}


namespace Mask

variable {f g : X → Table}



/-- Pointwise multiplication of single-site tables on a finite support. -/
def packed (S : Finset X) (f : X → Table) : Operator X :=
  Matrix.diagonal fun σ => ∏ i ∈ S, f i (σ (i,true)) (σ (i,false))

theorem packed_empty (f : X → Table) : packed ∅ f = 1 := by simp [packed]

theorem packed_one (S : Finset X) : packed S (fun _ _ _ => 1) = 1 := by simp [packed]

theorem packed_insert (hi : i ∉ S) (f : X → Table) :
    packed (insert i S) f = atSite i (f i) * packed S f := by
  rw [packed,packed,atSite,Matrix.diagonal_mul_diagonal]
  simp [Finset.prod_insert hi]

theorem packed_mul (S : Finset X) (f g : X → Table) :
    packed S f * packed S g = packed S (fun i a b => f i a b * g i a b) := by
  rw [packed,packed,packed,Matrix.diagonal_mul_diagonal]
  simp [Finset.prod_mul_distrib]

theorem packed_clean (S : Finset X) : Charge.clean S = packed S (fun _ => agree false) := by
  suffices ∀ l : List X, l.Nodup → tag l = packed l.toFinset (fun _ => agree false) by
    simpa [Charge.clean] using this S.toList (Finset.nodup_toList _)
  intro l
  induction l with
  | nil => simp [tag,packed_empty]
  | cons i l ih =>
    rw [List.nodup_cons]
    rintro ⟨hi,hl⟩
    rw [tag_cons,ih hl,List.toFinset_cons,packed_insert (by simpa using hi),good_eq_mask]

theorem packed_product (hf : ∀ i ∈ S, Contract (f i)) : Product S (packed S f) := by
  induction S using Finset.induction_on with
  | empty => rw [packed_empty];exact Product.one _
  | @insert i S hi ih =>
    rw [packed_insert hi]
    exact (Product.site (Finset.mem_insert_self ..) _ (hf _ (Finset.mem_insert_self ..))).mul
      ((ih (fun j h => hf j (Finset.mem_insert_of_mem h))).mono (Finset.subset_insert ..))



theorem Product.to_packed (h : Product S A) :
    ∃ (z : ℂ) (f : X → Table), ‖z‖ ≤ 1 ∧ (∀ i, Contract (f i)) ∧ A = z • packed S f := by
  induction h with
  | constant z hz =>
    exact ⟨z,fun _ _ _ => 1,hz,fun _ => Contract.up (by simp),by rw [packed_one]⟩
  | @site i hi f hf =>
    refine ⟨1,fun j a b => if j=i then f a b else 1,by simp,?_,?_⟩
    · intro j
      by_cases h : j=i
      · simpa [h] using hf
      simp only [ite_eq_right h]
      exact Contract.up (by simp)
    rw [one_smul,packed,atSite]
    simp only [Finset.prod_ite_eq',ite_eq_left hi]
  | mul _ _ ha hb =>
    obtain ⟨z,f,hz,hf,rfl⟩ := ha
    obtain ⟨v,g,hv,hg,rfl⟩ := hb
    refine ⟨z*v,_,?_,fun i => (hf i).prod (hg i),?_⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,packed_mul]

def bits (S : Finset X) (u : X → Bool → ℂ) : Operator X :=
  Charge.clean S * packed S (fun i a _ => u i a)

theorem restrict_bits (S : Finset X) (f : X → Table) :
    Charge.clean S * packed S f = bits S (fun i a => f i a (!a)) := by
  rw [bits,packed_clean,packed_mul,packed_mul]
  congr 1
  funext i a b
  cases a <;> cases b <;> simp [agree]

theorem Product.restrict_bits (h : Product S A) :
    ∃ (z : ℂ) (u : X → Bool → ℂ), ‖z‖ ≤ 1 ∧ (∀ i a, ‖u i a‖ ≤ 1) ∧
      Charge.clean S * A = z • bits S u := by
  obtain ⟨z,f,hz,hf,rfl⟩ := h.to_packed
  exact ⟨z,_,hz,fun i a => (hf i).bound a (!a),by rw [Matrix.mul_smul,Mask.restrict_bits]⟩


end Mask

end Charge
end Hubbard.Electron

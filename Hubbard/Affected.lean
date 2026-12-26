module

public import Hubbard.Observation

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

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]

def marked (s : Signs X m) : Finset X := Finset.univ.filter fun x => visits {x} s

theorem mem_marked {x : X} {s : Signs X m} : x ∈ marked s ↔ ∃ a l, s l (x,a) ≠ 1 := by
  simp [marked,visits]

theorem marked_one : marked (1 : Signs X m) = ∅ := by
  ext x
  simp [mem_marked]

theorem marked_mul {T : Finset X} {k : Signs X m} (hk : Local T k) (s : Signs X m) :
    marked (k*s) ⊆ marked s ∪ T := by
  intro x hx
  by_cases h : x ∈ T
  · exact Finset.mem_union_right _ h
  obtain ⟨a,l,ha⟩ := mem_marked.mp hx
  rw [Pi.mul_apply,Pi.mul_apply,hk x h a l,one_mul] at ha
  exact Finset.mem_union_left _ (mem_marked.mpr ⟨a,l,ha⟩)

theorem marked_card {T : Finset X} {k : Signs X m} (hk : Local T k) (s : Signs X m) :
    (marked (k*s)).card ≤ (marked s).card + T.card :=
  (Finset.card_le_card (marked_mul hk s)).trans (Finset.card_union_le ..)

def labels (Y : I → Finset X) (x : X) := Finset.univ.filter fun i => x ∈ Y i

omit [Fintype X] in
theorem mem_labels (Y : I → Finset X) (x : X) (i : I) :
    i ∈ labels Y x ↔ x ∈ Y i := by simp [labels]

variable {L : ℕ} (Y : I → Finset (Site L)) (n : ℕ)

def affected (s : Signs (Site L) m) :=
  (Halo.grow (marked s) n).biUnion (labels Y)

theorem affected_card {b : ℕ} (h : ∀ x, (labels Y x).card ≤ b) (s : Signs (Site L) m) :
    (affected Y n s).card ≤ (marked s).card * (2*n+1)^2 * b := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Halo.grow_card ..)

theorem unaffected {s : Signs (Site L) m} {i : I} (h : i ∉ affected Y n s) :
    Agree (Halo.grow (Y i) n) s 1 := by
  intro x hx a l
  by_contra hn
  have hx' : x ∈ marked s := mem_marked.mpr ⟨a,l,hn⟩
  obtain ⟨y,hy,hx⟩ := Finset.mem_biUnion.mp hx
  exact h (Finset.mem_biUnion.mpr ⟨y,Finset.mem_biUnion.mpr ⟨x,hx',Halo.symm hx⟩,
    (mem_labels _ _ _).mpr hy⟩)

variable {he : Even (L+3)} {D : I → Family (m:=m) (Site L)} {q η : ℝ}

theorem sum_norm (hd : ∀ i, Tested he (Y i) (D i) q) (hq : 0 ≤ q)
    (hη : 0 ≤ η) (h1 : ∀ i, ‖D i 1‖ ≤ η)
    {b : ℕ} (hb : ∀ x, (labels Y x).card ≤ b) (s : Signs (Site L) m) :
    ∑ i, ‖D i s‖ ≤ Fintype.card I*(η+2/8^n*q) +
      (marked s).card * (((2*n+1:ℕ)^2:ℕ):ℝ)*b*q := by
  let T := affected Y n s
  have hi (i : I) : ‖D i s‖ ≤ (η+2/8^n*q) + (if i ∈ T then q else 0) := by
    split
    · exact ((hd i).bound s).trans (le_add_of_nonneg_left (by positivity))
    rename_i hu
    rw [add_zero,add_comm η]
    exact (norm_le_norm_sub_add _ (D i 1)).trans (add_le_add
      ((hd i).tail (unaffected Y n hu)) (h1 i))
  apply (Finset.sum_le_sum (fun i _ => hi i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]
  gcongr
  exact_mod_cast affected_card Y n hb s

end Cube
end Record
end Hubbard.Electron

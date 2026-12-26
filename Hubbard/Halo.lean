module

public import Hubbard.LocalGrowth

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

namespace Halo
variable {L : ℕ}

def offsets (n : ℕ) : Finset Cell :=
  Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n

def box (x : Site L) (n : ℕ) := (offsets n).image fun a => x+project L a

theorem card (x : Site L) (n : ℕ) : (box x n).card ≤ (2*n+1)^2 := by
  refine Finset.card_image_le.trans_eq ?_
  rw [offsets,Finset.card_product,Int.card_Icc,sq]
  congr 1 <;> omega

theorem mem {x y : Site L} {n : ℕ} : y ∈ box x n ↔
    ∃ a : Cell, (-(n:ℤ) ≤ a.1 ∧ a.1 ≤ n) ∧ (-(n:ℤ) ≤ a.2 ∧ a.2 ≤ n) ∧
      x + project L a = y := by
  simp [box,offsets,and_assoc]

theorem center (x : Site L) (n : ℕ) : x ∈ box x n := by
  refine mem.mpr ⟨0,?_,?_,?_⟩ <;> simp [project]

theorem symm {x y : Site L} {n : ℕ} (h : y ∈ box x n) : x ∈ box y n := by
  obtain ⟨a,h1,h2,rfl⟩ := mem.mp h
  refine mem.mpr ⟨-a,?_,?_,?_⟩
  · simp only [Prod.fst_neg]; omega
  · simp only [Prod.snd_neg]; omega
  simp [add_assoc,← project_add,show project L 0 = 0 by simp [project]]

theorem triangle {x y z : Site L} {n m : ℕ} (h : y ∈ box x n) (g : z ∈ box y m) :
    z ∈ box x (n+m) := by
  obtain ⟨a,h1,h2,rfl⟩ := mem.mp h
  obtain ⟨b,g1,g2,rfl⟩ := mem.mp g
  refine mem.mpr ⟨a+b,?_,?_,?_⟩
  · simp only [Prod.fst_add]; omega
  · simp only [Prod.snd_add]; omega
  rw [project_add,add_assoc]

theorem mono {x y : Site L} {n m : ℕ} (h : y ∈ box x n) (hn : n ≤ m) : y ∈ box x m := by
  obtain ⟨a,h1,h2,rfl⟩ := mem.mp h
  exact mem.mpr ⟨a,by omega,by omega,rfl⟩

theorem next (he : Even (L+3)) (i : Site L) (b : Bool) :
    (squareBox he).next i b ∈ box i 1 := by
  exact mem.mpr ⟨step b,by cases b <;> simp [step],by cases b <;> simp [step],rfl⟩

def grow (Y : Finset (Site L)) (n : ℕ) := Y.biUnion fun x => box x n

theorem self (Y : Finset (Site L)) (n : ℕ) : Y ⊆ grow Y n :=
  fun x h => Finset.mem_biUnion.mpr ⟨_,h,center x n⟩

theorem grow_mono (Y : Finset (Site L)) {n m : ℕ} (h : n ≤ m) :
    grow Y n ⊆ grow Y m := by
  intro i hi
  obtain ⟨x,hx,hi⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨_,hx,mono hi h⟩

theorem grow_card (Y : Finset (Site L)) (n : ℕ) :
    (grow Y n).card ≤ Y.card*(2*n+1)^2 := by
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (fun i _ => card i n)).trans_eq (by simp)

theorem extend {Y : Finset (Site L)} {n : ℕ} {i j : Site L}
    (hi : i ∈ grow Y n) (hj : j ∈ box i 1) : j ∈ grow Y (n+1) := by
  obtain ⟨x,hx,hi⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨_,hx,triangle hi hj⟩

open Exchange Support

theorem enlarge (he : Even (L+3)) {Y T : Finset (Site L)} {n : ℕ}
    (ht : T ⊆ grow Y n) {p : Bond L} (hp : p ∈ touch he T) :
    ∃ S : Finset (Site L), T ⊆ S ∧ p.1 ∈ S ∧ tip (squareBox he) p ∈ S ∧
      S.card ≤ T.card+1 ∧ S ⊆ grow Y (n+1) := by
  have he' := next he p.1 p.2
  have hh := ht.trans (grow_mono Y (Nat.le_succ n))
  rcases (Finset.mem_filter.mp hp).2 with h|h
  · exact ⟨insert (tip (squareBox he) p) T,Finset.subset_insert ..,
      Finset.mem_insert_of_mem h,Finset.mem_insert_self ..,Finset.card_insert_le ..,
      Finset.insert_subset (extend (ht h) he') hh⟩
  exact ⟨insert p.1 T,Finset.subset_insert ..,Finset.mem_insert_self ..,
    Finset.mem_insert_of_mem h,Finset.card_insert_le ..,Finset.insert_subset
      (extend (ht h) (symm he')) hh⟩

end Halo
end Hubbard.Electron

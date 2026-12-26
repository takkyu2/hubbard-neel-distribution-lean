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

def string (l : List X) := (l.map (flipOne o)).prod

theorem str_cons (i : X) (l : List X) :
    string o (i::l) = flipOne o i * string o l := rfl

theorem flip_anti (h : i ≠ j) :
    flipOne o i * flipOne o j = -(flipOne o j * flipOne o i) := by
  have hu : (i,true) ≠ (j,true) := by simp [h]
  simp only [flipOne,add_mul,mul_add,c_swap o hu]
  abel

theorem flip_comm (i x y : X) : Commute (flipOne o i) (rail o false x y) := by
  have hh (b : Bool) : Commute (c o (i,true) b) (rail o false x y) := by
    apply sub_eq_zero.mp
    change bracket _ _ = _
    have hf : bracket (rail o false x y) (c o (i,true) b) = 0 := by
      simp [rail,bilinear,create,destroy,bracket_E_c]
    exact sub_eq_zero.mpr (sub_eq_zero.mp hf).symm
  exact (hh _).add_left (hh _)

theorem str_rail (l : List X) (x y : X) : Commute (string o l) (rail o false x y) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons i l ih => exact (flip_comm o i x y).mul_left ih

theorem str_outside {l : List X} (h : i ∉ l) : Commute (bad i) (string o l) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    exact ((bad_away o h.1 _ _).add_right (bad_away o h.1 _ _)).mul_right (ih h.2)



theorem str_erase {l : List X} (hi : i ∈ l) :
    flipOne o i * string o l = string o (l.erase i) ∨
    flipOne o i * string o l = -string o (l.erase i) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases h : i=j
    · subst j
      left
      rw [str_cons,← mul_assoc,flip_sq,one_mul,List.erase_cons_head]
    rw [List.erase_cons_tail (by simp [Ne.symm h]),str_cons,str_cons,← mul_assoc,flip_anti o h,
      neg_mul,mul_assoc]
    rcases ih ((List.mem_cons.mp hi).resolve_left h) with hf|hf
    · exact Or.inr (by rw [hf])
    exact Or.inl (by rw [hf,mul_neg,neg_neg])

theorem str_reduce {l : List X} (hl : ∀ i ∈ l, i ∈ S) :
    ∃ k : List X, (∀ i ∈ k, i ∈ S) ∧ k.Nodup ∧
      (string o l = string o k ∨ string o l = -string o k) := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,Or.inl rfl⟩
  | cons i l ih =>
    obtain ⟨k,hk,hN,hq⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    have hi := hl i (List.mem_cons_self ..)
    by_cases h : i ∈ k
    · refine ⟨k.erase i,fun j hj => hk j (List.mem_of_mem_erase hj),hN.erase _,?_⟩
      rw [str_cons]
      rcases hq with hq|hq
      · rw [hq]; exact str_erase o h
      rw [hq,mul_neg]
      rcases str_erase o h with he|he
      · exact Or.inr (by rw [he])
      exact Or.inl (by rw [he,neg_neg])
    refine ⟨i::k,by simp [hi];exact hk,List.nodup_cons.mpr ⟨h,hN⟩,?_⟩
    rw [str_cons,str_cons]
    rcases hq with hq|hq
    · exact Or.inl (by rw [hq])
    exact Or.inr (by rw [hq,mul_neg])



theorem str_zero {l : List X} (hi : i ∈ S) (h : i ∉ l) :
    clean S * string o (i::l) * clean S = 0 := by
  have hu : good i * flipOne o i = flipOne o i * bad i := by
    rw [flipOne,mul_add,good_flip,good_flip,add_mul]
  conv_lhs => lhs;lhs;rw [← clean_fixed hi]
  rw [str_cons,mul_assoc (clean S) (good i),← mul_assoc (good i),hu,mul_assoc (flipOne o i),
    (str_outside o h).eq]
  simp only [mul_assoc,clean_bad hi,mul_zero]

theorem str_sandwich {l : List X} (hl : ∀ i ∈ l, i ∈ S) (h : Mask.Product S A) :
    ∃ B, Mask.Product S B ∧ clean S * (string o l * A) * clean S = clean S * B := by
  have he : clean S * (string o l * A) * clean S =
      clean S * string o l * clean S * A := by
    have hc : Commute (clean S) A := tag_comm h.aligned _
    simp only [mul_assoc,← hc.eq]
  rw [he]
  obtain ⟨k,hk,hN,hs⟩ := str_reduce o hl
  cases k with
  | nil =>
    rcases hs with hs|hs
    · exact ⟨A,h,by rw [hs];simp [string,clean_sq]⟩
    exact ⟨-A,h.neg,by rw [hs];simp [string,clean_sq]⟩
  | cons i k =>
    have hz := str_zero o (hk i (List.mem_cons_self ..)) (List.nodup_cons.mp hN).1
    refine ⟨0,by simpa using Mask.Product.constant (S:=S) (0:ℂ) (by simp),?_⟩
    rcases hs with hs|hs <;> rw [hs] <;> simp only [mul_neg,neg_mul,hz,neg_zero,zero_mul,mul_zero]


end Charge
end Hubbard.Electron

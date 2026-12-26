module

public import Hubbard.HopCircuit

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



theorem shift_string (o : Ordering X) (h : Mask.Product S A) (l : List X) :
    ∃ B, Mask.Product S B ∧ A * string o l = string o l * B := by
  induction l generalizing A with
  | nil => exact ⟨A,h,by simp [string]⟩
  | cons k l ih =>
    obtain ⟨T,ht,he⟩ := h.majorana o k
    obtain ⟨B,hB,hq⟩ := ih ht
    exact ⟨B,hB,by rw [str_cons,← mul_assoc,he,mul_assoc,hq,mul_assoc]⟩

theorem Circuit.base (h : Circuit o G S d A) (hz : d=0) :
    ∃ l : List X, (∀ i ∈ l, i ∈ S) ∧ ∃ B, Mask.Product S B ∧ A = string o l * B := by
  induction h with
  | @mask A h => exact ⟨[],by simp,A,h,by simp [string]⟩
  | @flip i hi => exact ⟨[i],by simpa using hi,1,Mask.Product.one S,by simp [string]⟩
  | step _ _ _ => omega
  | @mul m n A B hA hB ih ig =>
    obtain ⟨l,hl,C,hC,he⟩ := ih (by omega)
    obtain ⟨k,hk,D,hD,hf⟩ := ig (by omega)
    obtain ⟨E,hE,hh⟩ := shift_string o hC k
    refine ⟨l++k,?_,E*D,hE.mul hD,?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (hl _) (hk _)
    rw [he,hf,mul_assoc,← mul_assoc C,hh]
    simp [string,mul_assoc]

theorem Circuit.no_steps (h : Circuit o G S 0 A) :
    ∃ B, Mask.Product S B ∧ clean S * A * clean S = clean S * B := by
  obtain ⟨l,hl,D,hD,rfl⟩ := h.base rfl
  exact str_sandwich o hl hD


end Charge
end Hubbard.Electron

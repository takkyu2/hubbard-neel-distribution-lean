module

public import Hubbard.SiteMask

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
namespace Mask
variable {f g : Table}



def shift (s : Bool) (f : Table) : Table :=
  if s then fun a b => f (!a) b else fun a b => f a (!b)

theorem Contract.shifted (hf : Contract f) (s : Bool) : Contract (shift s f) := by
  cases s
  · exact hf.pull id Bool.not
  exact hf.pull Bool.not id

theorem next (i : X) (s b : Bool) (f : Table) :
    atSite i f * c o (i,s) b = c o (i,s) b * atSite i (shift s f) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,action,c_action,c_action]
  by_cases h : σ (i,s) = b
  · subst b
    cases s <;> simp [action,shift,mul_left_comm]
  simp [h]

theorem far (h : i ≠ j) (s b : Bool) (f : Table) :
    Commute (atSite i f) (c o (j,s) b) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [← Matrix.mulVec_mulVec,action,c_action]
  split <;> simp [h,mul_left_comm]

def after (i j : X) (s : Bool) (f : Table) := if i=j then shift s f else f

omit [Fintype X] in
theorem after_ok (hf : Contract f) (i j : X) (s : Bool) : Contract (after i j s f) := by
  rw [after];split
  · exact hf.shifted s
  exact hf

theorem pass_letter (i j : X) (s b : Bool) (f : Table) :
    atSite i f * c o (j,s) b = c o (j,s) b * atSite i (after i j s f) := by
  rw [after];split
  next h => subst j; exact Mask.next ..
  next h => exact (far o h s b f).eq



inductive Product (S : Finset X) : Operator X → Prop
  | constant (z : ℂ) (hz : ‖z‖ ≤ 1) : Product S (z • 1)
  | site {i : X} (hi : i ∈ S) (f : Table) (hf : Contract f) : Product S (atSite i f)
  | mul {A B : Operator X} (ha : Product S A) (hb : Product S B) : Product S (A*B)

theorem Product.one (S : Finset X) : Product S 1 := by
  simpa using Product.constant (X:=X) (S:=S) 1 (by simp)

theorem Product.neg (h : Product S A) : Product S (-A) := by
  simpa using (Product.constant (-1) (by simp)).mul h

theorem Product.norm (h : Product S A) : ‖A‖ ≤ 1 := by
  induction h with
  | constant z hz => simpa [norm_smul] using hz
  | site hi f hf => exact site_norm _ hf
  | mul _ _ h k => exact (Bound.mul h k).trans (by norm_num)

theorem Product.aligned (h : Product S A) : Aligned A := by
  induction h with
  | constant z hz => exact fun i => (Commute.one_right _).smul_right z
  | site hi f hf => exact site_aligned _ _
  | mul _ _ h k => exact fun i => (h i).mul_right (k i)

theorem Product.mono (h : Product S A) {U : Finset X} (hg : S ⊆ U) : Product U A := by
  induction h with
  | constant z hz => exact .constant z hz
  | site hi f hf => exact .site (hg hi) f hf
  | mul _ _ h k => exact h.mul k



theorem Product.twist (h : Product S A) (j : X) (s : Bool) :
    ∃ B, Product S B ∧ ∀ b, A * c o (j,s) b = c o (j,s) b * B := by
  induction h with
  | constant z hz =>
    exact ⟨_,.constant z hz,fun b => ((Commute.one_left _).smul_left z).eq⟩
  | @site i hi f hf => exact ⟨_,.site hi _ (after_ok hf i j s),fun _ => pass_letter ..⟩
  | mul _ _ h k =>
    obtain ⟨A',hA,he⟩ := h
    obtain ⟨B',hB,hf⟩ := k
    exact ⟨_,hA.mul hB,fun b => by rw [mul_assoc,hf,← mul_assoc,he,mul_assoc]⟩

theorem Product.majorana (h : Product S A) (i : X) :
    ∃ B, Product S B ∧ A * flipOne o i = flipOne o i * B := by
  obtain ⟨B,hB,hg⟩ := h.twist o i true
  exact ⟨B,hB,by rw [flipOne,mul_add,hg,hg,add_mul]⟩

theorem Product.rail (h : Product S A) (s : Bool) (i j : X) :
    ∃ B, Product S B ∧ A * Charge.rail o s i j = Charge.rail o s i j * B := by
  obtain ⟨C,hC,hg⟩ := h.twist o i s
  obtain ⟨B,hB,hk⟩ := hC.twist o j s
  refine ⟨B,hB,?_⟩
  rw [Charge.rail,bilinear,create,destroy,← mul_assoc,hg,mul_assoc,hk,mul_assoc]


end Mask
end Charge
end Hubbard.Electron

module

public import Hubbard.SlideMask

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



def bitSign (b : Bool) : ℂ := if b then 1 else -1

theorem bitSign_bound (b : Bool) : ‖bitSign b‖ ≤ 1 := by cases b <;> simp [bitSign]

def agree (l a b : Bool) : ℂ := if (a==b) = l then 1 else 0

theorem agree_ok (l : Bool) : Contract (agree l) := by
  have hu := Contract.split (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  have hv := Contract.split (fun a => bitSign l * bitSign a) bitSign
    (by intro a;cases l <;> cases a <;> simp [bitSign]) bitSign_bound
  have hh := hu.mix hv (1/2) (by constructor <;> norm_num)
  convert hh using 1
  funext a b
  cases l <;> cases a <;> cases b <;> norm_num [agree,bitSign,Complex.real_smul]

theorem bad_eq_mask (i : X) : bad i = atSite i (agree true) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [bad_action,action]
  by_cases h : σ (i,true) = σ (i,false) <;> simp [defect,agree,h]

theorem good_eq_mask (i : X) : good i = atSite i (agree false) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [good_action,action]
  by_cases h : σ (i,true) = σ (i,false) <;> simp [defect,agree,h]



theorem Product.defect (hi : i ∈ S) : Product S (bad i) := by
  rw [bad_eq_mask]
  exact .site hi _ (agree_ok _)

theorem Product.singly (hi : i ∈ S) : Product S (good i) := by
  rw [good_eq_mask]
  exact .site hi _ (agree_ok _)

theorem Product.clean (S : Finset X) : Product S (Charge.clean S) := by
  suffices ∀ l : List X, (∀ i ∈ l, i ∈ S) → Product S (tag l) from this S.toList (by simp)
  intro l
  induction l with
  | nil => exact fun _ => Product.one S
  | cons i l ih =>
    intro h
    exact (Product.singly (h i (by simp))).mul (ih (fun j hj => h j (by simp [hj])))

theorem Product.single (hi : i ∈ S) (a : Bool) : Product S (Record.single o i a) := by
  have h (b : Bool) : ∀ c : Bool, ‖if c = b then (1:ℂ) else 0‖ ≤ 1 :=
    fun c => by split <;> simp
  convert Product.site hi _ (Contract.split _ _ (h a) (h (!a))) using 1
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Record.single,← Matrix.mulVec_mulVec,action]
  simp only [Matrix.sub_mulVec,Pi.sub_apply,Matrix.one_mulVec,n_eq,number_action]
  cases a <;> cases h : σ (i,true) <;> cases g : σ (i,false) <;> simp [h,g]

theorem Product.seat (hx : x ∈ S) (hy : y ∈ S) : Product S (Charge.seat o x y) :=
  (Product.single o hx true).mul (Product.single o hy false)



theorem Product.local_support (h : Product S A) : Support.In o S A := by
  induction h with
  | constant z hz => exact (Support.identity o S).scale _
  | @site i hi f hf =>
    intro j k s t hj hk
    exact (far o (i:=i) (j:=j) (by grind) s true f).mul_right
      (far o (i:=i) (j:=k) (by grind) t false f)
  | mul _ _ e g => exact e.mul g

theorem Product.test (h : Product S A) : Test o S.card A :=
  ⟨fun i => Or.inl (h.aligned i),h.norm,S,le_rfl,h.local_support o⟩


end Mask
end Charge
end Hubbard.Electron

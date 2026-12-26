module

public import Hubbard.Majorana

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
variable (G : Lattice X)
variable {d m n : ℕ}

/-- Only down-spin hopping edges contribute to the transport count.
Up-spin letters and diagonal multipliers need no new down-spin edge. -/
inductive Circuit (o : Ordering X) (G : Lattice X) (S : Finset X) : ℕ → Operator X → Prop
  | mask {D : Operator X} (h : Mask.Product S D) : Circuit o G S 0 D
  | flip {i : X} (hi : i ∈ S) : Circuit o G S 0 (flipOne o i)
  | step {x y : X} (hx : x ∈ S) (hy : y ∈ S) (h : 0 < multiplicity G x y) :
      Circuit o G S 1 (rail o false y x)
  | mul {m n : ℕ} {A B : Operator X} (hA : Circuit o G S m A) (hB : Circuit o G S n B) :
      Circuit o G S (m+n) (A*B)

variable {o G}

theorem Circuit.mono (ha : Circuit o G S d A) {U : Finset X} (h : S ⊆ U) :
    Circuit o G U d A := by
  induction ha with
  | mask hD => exact .mask (hD.mono h)
  | flip hi => exact .flip (h hi)
  | step hx hy hxy => exact .step (h hx) (h hy) hxy
  | mul _ _ h1 h2 => exact h1.mul h2

theorem Circuit.neg (ha : Circuit o G S d A) : Circuit o G S d (-A) := by
  simpa using ha.mul (Circuit.mask ((Mask.Product.one S).neg))



theorem Circuit.prefix (ha : Circuit o G S m A) (hb : Circuit o G S n B) (hz : m = 0) :
    Circuit o G S n (A*B) := by simpa [hz] using ha.mul hb

theorem Circuit.upLetter (hi : i ∈ S) (b : Bool) :
    Circuit o G S 0 (c o (i,true) b) := by
  let u : Bool → ℂ := fun a => if a = !b then 1 else 0
  have hu : ∀ a, ‖u a‖ ≤ 1 := by
    intro a
    dsimp [u]
    split <;> simp
  have he : c o (i,true) b = flipOne o i * atSite i (fun a _ => u a) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    funext σ
    simp only [flipOne,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Pi.add_apply,c_action,action]
    cases σ (i,true) <;> cases b <;> simp [u]
  rw [he]
  exact (Circuit.flip hi).mul (Circuit.mask (.site hi _ (.up hu)))

theorem Circuit.upRail (hx : x ∈ S) (hy : y ∈ S) :
    Circuit o G S 0 (rail o true x y) :=
  (Circuit.upLetter hx true).mul (Circuit.upLetter hy false)

theorem Circuit.exchange (hx : x ∈ S) (hy : y ∈ S) (h : 0 < multiplicity G x y) (hne : x ≠ y) :
    Circuit o G S 1 (oriented o x y) := by
  have ht := (Circuit.step (o:=o) hx hy h).mul (Circuit.upRail hx hy)
  rw [rail_back o hne] at ht
  simpa using ht.neg



theorem major_test (hi : i ∈ S) :
    Homogeneous (flipOne o i) ∧ ‖flipOne o i‖ ≤ 1 ∧ Support.In o S (flipOne o i) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    by_cases h : k=i
    · subst k
      right
      rw [Flips,flipOne,mul_add,bad_flip,bad_flip,← add_mul,← mul_add,good,
        sub_add_cancel,mul_one]
    exact Or.inl ((bad_away o h _ _).add_right (bad_away o h _ _))
  · exact (Bound.gate (U:=flipOne o i) (by change _ᴴ * _ = _;rw [flip_adj,flip_sq])).le
  intro x y s t hx hy
  have hx' : x ≠ i := by grind
  have hy' : y ≠ i := by grind
  have ht (b : Bool) : Commute (bilinear o x s y t) (c o (i,true) b) := by
    apply sub_eq_zero.mp
    change bracket _ _ = _
    simp [bilinear,create,destroy,bracket_E_c,hx',hy']
  exact ((ht _).add_right (ht _)).symm

theorem rail_parity (o : Ordering X) (s : Bool) (x y : X) :
    Homogeneous (rail o s x y) := by
  intro k
  by_cases h : x=y
  · subst y;exact Or.inl (bad_n o k _ _)
  by_cases hk : k=x
  · subst k
    right
    rw [rail,Flips,bad_bil_l o h,← mul_add,good,sub_add_cancel,mul_one]
  by_cases hj : k=y
  · subst k
    right
    rw [rail,Flips,bad_bil_r o (Ne.symm h),← mul_add,good,sub_add_cancel,mul_one]
  exact Or.inl (bad_bil_away o hk hj s s)



theorem Circuit.boundary (ha : Circuit o G S d A) :
    Homogeneous A ∧ ‖A‖ ≤ 1 ∧ Support.In o S A := by
  induction ha with
  | mask h => exact ⟨fun _ => Or.inl (h.aligned _),h.norm,h.local_support o⟩
  | flip hi => exact major_test hi
  | step hx hy _ => exact ⟨rail_parity o false _ _,Bound.bil o _ _ _ _,Support.bil o hy hx _ _⟩
  | mul _ _ h k => exact ⟨h.1.product k.1,
    (Bound.mul h.2.1 k.2.1).trans (by norm_num),h.2.2.mul k.2.2⟩

theorem Circuit.test (ha : Circuit o G S d A) : Test o S.card A :=
  ⟨ha.boundary.1,ha.boundary.2.1,S,le_rfl,ha.boundary.2.2⟩


end Charge
end Hubbard.Electron

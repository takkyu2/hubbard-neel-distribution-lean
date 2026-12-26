module

public import Hubbard.HopSums
public import Hubbard.Halo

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



theorem Circuit.lowering (hi : i ∈ S) : Circuit o G S 0 (lower o i) :=
  (Circuit.flip hi).mul (Circuit.mask (.defect hi))

theorem step_price (hx : x ∈ S) (hy : y ∈ S) (h : 0 < multiplicity G x y) :
    Spend o G S 1 (Exchange.transfer o x y) 4 := by
  rw [Exchange.transfer,Fintype.sum_bool]
  have hU : Spend o G S 1 (link o x y true) 2 :=
    (((Circuit.upRail hx hy).spend.add (Circuit.upRail hy hx).spend).lift (Nat.zero_le 1)).bound (by norm_num)
  have hD : Spend o G S 1 (link o x y false) 2 :=
    ((Circuit.step hy hx (reverse_hit h)).spend.add (Circuit.step hx hy h).spend).bound (by norm_num)
  exact (hU.add hD).bound (by norm_num)

theorem make_price (hx : x ∈ S) (hy : y ∈ S) (h : 0 < multiplicity G x y) :
    Spend o G S 1 (make o x y) 4 := by
  simpa only [make,active,mul_one,Nat.add_zero] using (step_price (o:=o) hx hy h).mul
    (Circuit.mask ((Mask.Product.singly hx).mul (.singly hy))).spend

theorem piece_price (hx : x ∈ S) (hy : y ∈ S) (h : 0 < multiplicity G x y) (p : Piece) :
    Spend o G S 1 (edge o x y p) 12 := by
  have hm := make_price (o:=o) hx hy h
  cases p with
  | up => exact hm.bound (by norm_num)
  | down => exact hm.adjoint.bound (by norm_num)
  | flat => exact ((step_price hx hy h).sub (hm.add hm.adjoint)).bound (by norm_num)



theorem nested_price (hi : i ∈ S) (w : List (Letter X))
    (hw : ∀ a ∈ w, a.1.1 ∈ S ∧ tip G a.1 ∈ S) :
    Spend o G S w.length (nested o G i w) (24^w.length) := by
  induction w with
  | nil => rw [List.length_nil,pow_zero];exact (Circuit.lowering hi).spend
  | cons a w ih =>
    obtain ⟨hx,hy⟩ := hw a (List.mem_cons_self ..)
    have hh := (piece_price (o:=o) hx hy (multiplicity_pos G a.1.1 a.1.2) a.2).comm
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))
    rw [Nat.add_comm 1] at hh
    rw [List.length_cons,pow_succ']
    exact hh.bound (by norm_num)



theorem Spend.zero : Spend o G S d 0 0 := by
  simpa using (((Circuit.mask (o:=o) (G:=G) (.one S)).spend.lift (Nat.zero_le d)).scale 0)

theorem Spend.local_support (h : Spend o G S d A b) : Support.In o S A := by
  obtain ⟨I,F,w,a,hw,ha,rfl⟩ := h
  intro x y s t hx hy
  refine Commute.sum_left _ _ _ fun i _ => ?_
  obtain ⟨_,_,hi⟩ := hw i
  exact (hi.boundary.2.2 x y s t hx hy).smul_left _

theorem remote_piece (h : Support.In o S A) (hx : x ∉ S) (hy : y ∉ S) (p : Piece) :
    Commute A (edge o x y p) := by
  exact edge_built o x y p A (away_local h hx).symm (away_local h hy).symm
    (Commute.sum_right _ _ _ fun s _ =>
      (h x y s s hx hy).add_right (h y x s s hy hx))


end Charge
end Hubbard.Electron

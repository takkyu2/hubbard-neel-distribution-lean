module

public import Hubbard.OnsiteTurn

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


open Record


def oriented (j k : X) := turn o j true * turn o k false

theorem ordered_far (h : j ≠ k) (t : Bool) :
    Commute (good j) (turn o k t) := (Commute.one_left _).sub_left (bad_bil_away o h h _ _)

theorem oriented_origin (h : j ≠ k) :
    active j k * oriented o j k = oriented o j k ∧
    oriented o j k * active j k = oriented o j k := by
  rw [active,oriented,(ordered_far o h.symm true).mul_mul_mul_comm,
    (ordered_far o h false).symm.mul_mul_mul_comm]
  simp only [(turn_on o j true).1,(turn_on o k false).1,(turn_on o j true).2,
    (turn_on o k false).2,and_self]

theorem proj_comm (i j : X) (s t : Bool) : Commute (single o i s) (single o j t) := by
  have hh (a b) : Commute (n o i a) (n o j b) := n_commute o _ _ _ _
  unfold single
  exact ((hh _ _).mul_right ((Commute.one_right _).sub_right (hh _ _))).mul_left
    ((Commute.one_left _).sub_left ((hh _ _).mul_right
      ((Commute.one_right _).sub_right (hh _ _))))


def classical (j k : X) := active j k * diagonal o j k * active j k
def spinBond (j k : X) := classical o j k - (oriented o j k + oriented o k j)

theorem projected_exchange (G : Lattice X) (h : j ≠ k) :
    active j k * effective o G j k * active j k = spinBond o j k := by
  have ha : active j k * (flipHop o G j k * active j k) = oriented o j k := by
    rw [flip_active o G h]
    change active j k * (oriented o j k * active j k) = _
    rw [(oriented_origin o h).2,(oriented_origin o h).1]
  have hb : active j k * (flipHop o G k j * active j k) = oriented o k j := by
    rw [active_swap,flip_active o G h.symm]
    change active k j * (oriented o k j * active k j) = _
    rw [(oriented_origin o h.symm).2,(oriented_origin o h.symm).1]
  rw [effective,mul_sub,sub_mul,mul_assoc _ (_ + _),add_mul,mul_add,ha,hb]
  rfl

theorem unperturbed_spin (G : Lattice X) (h : j ≠ k) :
    unperturbed o j k = spinBond o j k + spinBond o j k := by
  rw [unperturbed,make_sq o G h,mul_add,add_mul,projected_exchange o G h]

theorem classical_comm (i j k : X) (s : Bool) :
    Commute (classical o j k) (single o i s) := by
  have hu (l : X) : Commute (n o l true) (single o i s) :=
    (show Commute (n o l true) (n o i s) from n_commute ..).mul_right
      ((Commute.one_right _).sub_right (show Commute _ (n o i (!s)) from n_commute ..))
  have hg (l : X) := (Commute.one_left _).sub_left (proj_aligned o i s l)
  have ha := (hg j).mul_left (hg k)
  exact (ha.mul_left ((((hu j).add_left (hu k)).sub_left ((hu j).mul_left (hu k))).sub_left
    ((hu k).mul_left (hu j)))).mul_left ha

theorem spin_comm_off (G : Lattice X) (h : j ≠ k) {l : X} (hj : l ≠ j) (hk : l ≠ k)
    (s : Bool) : Commute (unperturbed o j k) (single o l s) := by
  rw [unperturbed_spin o G h]
  have hu : Commute (oriented o j k) (single o l s) :=
    ((proj_far o hj s true).mul_right (proj_far o hk s false)).symm
  have hv : Commute (oriented o k j) (single o l s) :=
    ((proj_far o hk s true).mul_right (proj_far o hj s false)).symm
  have hm := (classical_comm o l j k s).sub_left (hu.add_left hv)
  exact hm.add_left hm

theorem unperturbed_swap (j k : X) :
    unperturbed o j k = unperturbed o k j := by rw [unperturbed,make_swap];rfl

end Charge
end Hubbard.Electron

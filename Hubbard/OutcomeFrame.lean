module

public import Hubbard.AxisProduct
public import Hubbard.LocalizeBonds

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)
    {i j k : X} {p : ProbabilityMeasure Axis} {A : Operator X}

theorem fixed_atom (r : Space X) (q : Config X) (i : X) :
    axisP G o i (r i) (q i) * atom G o r q = atom G o r q := by
  suffices ∀ l : List X, i ∈ l → axisP G o i (r i) (q i) * stack G o r l q =
      stack G o r l q from this _ (by simp)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro h
    rw [stack_cons,← mul_assoc]
    by_cases hij : i=j
    · subst j;rw [axisP_table,ite_eq_left rfl]
    rw [(axisP_pair G o hij _ _ _ _).eq,mul_assoc,ih ((List.mem_cons.mp h).resolve_left hij)]

theorem atom_adj (r : Space X) (q : Config X) : (atom G o r q)ᴴ = atom G o r q :=
  stack_adj G o r (Finset.nodup_toList _) q

theorem discard (r : Space X) {p q : Config X} (hp : p i ≠ q i)
    (hc : Commute A (axisP G o i (r i) (q i))) :
    atom G o r p * A * atom G o r q = 0 := by
  have ha : atom G o r p * axisP G o i (r i) (p i) = atom G o r p := by
    simpa only [Matrix.conjTranspose_mul,atom_adj,axisP_adj] using
      congrArg Matrix.conjTranspose (fixed_atom G o r p i)
  rw [← ha,← fixed_atom G o r q i]
  simp only [mul_assoc]
  rw [← mul_assoc A,hc.eq,mul_assoc (axisP G o i (r i) (q i)),
    ← mul_assoc (axisP G o i (r i) (p i)),axisP_table,ite_eq_right hp,zero_mul,mul_zero]

/-- At a defect the measured direction is the chosen axis. The sign does
not require an extra random bit since this axis itself is sampled. -/
def binaryFrame (r : Space X) : IMS.Frame o where
  P := atom G o r
  adj := atom_adj G o r
  sq := stack_sq G o r (Finset.nodup_toList _)
  orth := by
    intro p q h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    simpa only [mul_one] using discard G o r hi (Commute.one_left _)
  total := atom_sum G o r
  defects p j := (stack_comm G o r _ p fun i _ => axisP_charge G o i j _ _).symm
  number p := (stack_comm G o r _ p fun i _ => (axisP_N G o i _ _).symm).symm
  sparse := by
    intro p q i j h
    unfold IMS.Step at h
    push Not at h
    obtain ⟨k,hk,hk',hh⟩ := h
    exact discard G o r hh (axisP_away G o hk hk' _ _)

end Readout
end Hubbard.Electron

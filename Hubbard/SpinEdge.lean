module

public import Hubbard.SpinSelect
public import Hubbard.DensityWords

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


open Current
variable {i : X} {Ω : Set X}

theorem Aligned.brackets (ha : Aligned A) (hb : Aligned B) : Aligned (bracket A B) :=
  fun i => ((ha i).mul_right (hb i)).sub_right ((hb i).mul_right (ha i))

theorem Aligned.good_commute (ha : Aligned A) (i : X) : Commute (good i) A :=
  (Commute.one_left _).sub_left (ha i)

theorem aligned_oriented (i j : X) : Aligned (oriented o i j) :=
  fun k => (turn_aligned o i true k).mul_right (turn_aligned o j false k)

theorem generator_local (G : Lattice X) (h : j ≠ k) : Aligned (unperturbed o j k) := by
  intro i
  rw [unperturbed_spin o G h]
  have hx : Commute (bad i) (diagonal o j k) := by
    have hm (j) := bad_n o i j true
    exact (((hm j).add_right (hm k)).sub_right ((hm j).mul_right (hm k))).sub_right
      ((hm k).mul_right (hm j))
  have ha := comm_active i j k
  have ho : Commute (bad i) (spinBond o j k) :=
    ((ha.mul_right hx).mul_right ha).sub_right
      ((aligned_oriented o j k i).add_right (aligned_oriented o k j i))
  exact ho.add_right ho

theorem choose_from_comm (h : Aligned A) (i : X) :
    chooseUp o i A = single o i true * bracket (single o i true) A := by
  have he : single o i true * good i = single o i true := by
    rw [split_good o,mul_add,proj_table,proj_table,ite_eq_left rfl,ite_eq_right (by decide),add_zero]
  have hh : single o i true * A * good i = single o i true * A := by
    rw [mul_assoc,← (h.good_commute i).eq,← mul_assoc,he]
  rw [split_good o, mul_add] at hh
  rw [chooseUp,bracket,mul_sub,← mul_assoc,proj_table,ite_eq_left rfl,← mul_assoc]
  exact eq_sub_of_add_eq' hh

variable {L : ℕ} (he : Even (L+3)) (ω : Ordering (Site L))
local notation "Λ" => squareBox he

theorem generator_aligned : Aligned (spinGenerator he ω) := by
  intro x
  exact (Commute.sum_right _ _ _ (fun d _ =>
    generator_local ω Λ (show d.1 ≠ tip Λ d from (squareBox he).ne _ _) x)).neg_right

def alphabetS (p : Slot (Site L)) : Operator (Site L) :=
  if p.2 then bracket (spinGenerator he ω) (single ω p.1 true) else single ω p.1 true

variable {x y : Site L} {Y : Set (Site L)}

theorem edge_witness (h : 0 < multiplicity Λ x y) :
    ∃ d : Bond L, (x=d.1 ∧ y=tip Λ d) ∨ (y=d.1 ∧ x=tip Λ d) := by
  by_contra! hh
  have hz (k : Site L) (b : Bool) : hits x y k ((squareBox he).next k b) = 0 := by
    specialize hh (k,b)
    unfold hits
    simp only [tip] at hh
    split <;> grind
  simp [multiplicity,hz] at h

theorem oriented_step (hx : x ∈ Y) (hy : y ∈ Y) (h : 0 < multiplicity Λ x y) :
    Cost (alphabetS he ω) Y (oriented ω x y) 3 1 1 := by
  obtain ⟨d,hd⟩ := edge_witness he h
  have h0 := single_edge he ω d hd
  rw [choose_from_comm ω ((generator_aligned he ω).brackets (proj_aligned ω y true))] at h0
  have h1 : Cost (alphabetS he ω) Y (single ω x true) 1 0 1 :=
    Cost.pulse _ hx false
  have h2 : Cost (alphabetS he ω) Y (bracket (spinGenerator he ω) (single ω y true)) 1 1 1 :=
    Cost.pulse _ hy true
  have hw := (h1.mul (h1.comm h2)).scale (1/2)
  rw [h0,Complex.coe_smul,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
    one_smul] at hw
  exact hw.bound (by norm_num)

end Charge
end Hubbard.Electron

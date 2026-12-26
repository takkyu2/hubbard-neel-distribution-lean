module

public import Hubbard.HopSums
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


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}



theorem route_bracket (h : x ≠ y) (i : X) :
    bracket (rail o false y i) (rail o false i x) = rail o false y x := by
  simp [rail,bilinear,create,destroy,bracket_E_E,Ne.symm h]

theorem travel (h : Current.Walk G (↑S) x y d) :
    0 < d ∧ Spend o G S d (rail o false y x) (2^(d-1)) := by
  induction h with
  | adjacent hx hy _ hp => exact ⟨by decide,(Circuit.step hx hy hp).spend⟩
  | @step j l d prev hl h g hp ih =>
    obtain ⟨_,hj,_⟩ := Current.ends G prev
    have he := (Circuit.step (o:=o) hj hl hp).spend.comm ih.2
    rw [route_bracket g, Nat.add_comm 1] at he
    refine ⟨by omega,he.bound ?_⟩
    rw [Nat.add_sub_cancel,← Nat.sub_add_cancel ih.1]
    simp [pow_succ,mul_comm]

theorem travel_exchange (h : Current.Walk G (↑S) x y d) :
    Spend o G S d (oriented o x y) (2^(d-1)) := by
  obtain ⟨hx,hy,hn⟩ := Current.ends G h
  have hc := (travel (o:=o) h).2.mul (Circuit.upRail hx hy).spend
  rw [rail_back o hn,mul_one] at hc
  simpa using hc.neg

theorem travel_current (h : Current.Walk G (↑S) x y d) :
    Spend o G S d (Current.twist o x y) (2^d) := by
  have hc := travel_exchange (o:=o) h
  have he : (oriented o x y)ᴴ = oriented o y x := by
    change (plus o x * minus o y)ᴴ = plus o y * minus o x
    rw [Matrix.conjTranspose_mul,adj_plus,adj_minus]
  have hf := hc.adjoint
  rw [he] at hf
  refine (hc.sub hf).bound ?_
  have hd := (travel (o:=o) h).1
  rw [← two_mul,← pow_succ',Nat.sub_add_cancel hd]


end Charge
end Hubbard.Electron

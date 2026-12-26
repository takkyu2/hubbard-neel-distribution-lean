module

public import Hubbard.HeatMode

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Set
namespace Hubbard.ChargeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b d M C : ℝ} {f g : ℝ → E} {B B' : ℝ → ℝ}


variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem first {I : Type*} (D : Tree I) (T r t : ℝ) (v : I → E) (i : I) :
    D.predict T r v 1 i t =
      if D.mode i < 0 then 0 else Real.exp (D.mode i * (t-T)) • v i := by
  rw [Tree.predict]
  split <;> simp [solve,Tree.coupling,Tree.predict,smul_smul,← Real.exp_add,
    mul_add,mul_neg,sub_eq_add_neg]

theorem gap_integral (T : ℝ) (v : E) :
    solve (-1/2) 0 0 (fun s => Real.exp ((s-T)/2) • v) T =
      (1 - Real.exp (-T)) • v := by
  have h (s : ℝ) :
      Real.exp (-(-1/2*s)) • Real.exp ((s-T)/2) • v =
      Real.exp s • (Real.exp (-T/2) • v) := by
    rw [smul_smul,smul_smul,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  simp only [solve,h,smul_zero,zero_add,intervalIntegral.integral_smul_const,integral_exp,
    Real.exp_zero]
  rw [smul_smul,smul_smul]
  congr 1
  rw [mul_sub,sub_mul,mul_one,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    show -1/2*T+T+-T/2 = 0 by ring,Real.exp_zero,show -1/2*T+-T/2 = -T by ring]

end Hubbard.ChargeFlow

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

open ChargeFlow
variable {L : ℕ} (he : Even (L+3))
local notation "Λ" => squareBox he
variable (ω : Ordering (Site L)) (i : Site L)
variable {T r ε b e : ℝ} {q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]


def firstEdge (d : Bond L) := make ω d.1 (tip Λ d)

def rising := ∑ d ∈ fan i, bracket (firstEdge he ω d) (lower ω i)

theorem first_children (T r t : ℝ) (d : Bond L) :
    ∑ a : Piece, (tree he i 24).predict T r (nested ω Λ i) 1 [(d,a)] t =
      Real.exp ((t-T)/2) • bracket (firstEdge he ω d) (lower ω i) := by
  have he' : (Finset.univ:Finset Piece) = {.up,.down,.flat} := rfl
  rw [he']
  simp only [Finset.sum_insert (by decide : Piece.up ∉ ({.down,.flat}:Finset Piece)),
    Finset.sum_insert (by decide : Piece.down ∉ ({.flat}:Finset Piece)),Finset.sum_singleton,
    ChargeFlow.first,tree,depth,height]
  norm_num [nested,firstEdge,move,edge]
  rw [one_div,inv_mul_eq_div]

theorem first_coupling (T r : ℝ) :
    (tree he i 24).coupling r ((tree he i 24).predict T r (nested ω Λ i) 1) [] =
    (fun t => Real.exp ((t-T)/2) • (-r) • rising he ω i) := by
  funext t
  rw [Tree.coupling,child_sum,choices,links,Finset.sum_product]
  simp only [first_children,rising,Finset.smul_sum,smul_comm (-r)]

theorem second_step (T r : ℝ) :
    correction he ω i T r 2 =
      (1 - Real.exp (-T)) • (-r) • rising he ω i := by
  rw [correction,Tree.predict,ite_eq_left (by norm_num [tree,depth]),first_coupling]
  rw [show (tree he i 24).mode [] = -1/2 by norm_num [tree,depth]]
  exact gap_integral T ((-r) • rising he ω i)

def outgoing := ∑ d ∈ fan i, firstEdge he ω d

theorem forces_defect {d : Bond L} (hd : d ∈ fan i) :
    bad i * firstEdge he ω d = firstEdge he ω d := by
  have hh (x y : Site L) (hxy : x ≠ y) : bad x * make ω x y = make ω x y := by
    rw [make,← mul_assoc,flip ω hxy,mul_assoc,active_l]
  have hne : d.1 ≠ tip Λ d := (squareBox he).ne _ _
  have hx : i = d.1 ∨ i = tip Λ d := by
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hd
    cases b <;> simp [tip,squareBox]
  rcases hx with h|h
  · rw [h]
    exact hh _ _ hne
  rw [h,firstEdge,make_swap]
  exact hh _ _ hne.symm

theorem rising_reset : (lower ω i)ᴴ * rising he ω i = -(outgoing he ω i) := by
  rw [rising,Finset.mul_sum,outgoing,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have ha : (lower ω i)ᴴ * bad i = 0 := by
    rw [← bad_adj i,← Matrix.conjTranspose_mul,lower_bad,Matrix.conjTranspose_zero]
  have hb := forces_defect he ω i hd
  have hc : (lower ω i)ᴴ * firstEdge he ω d = 0 := by
    rw [← hb,← mul_assoc,ha,zero_mul]
  rw [bracket,mul_sub,← mul_assoc,hc,zero_mul,← mul_assoc,lower_sq,hb,zero_sub]

def firstResidual (T r : ℝ) :=
  bad i - (1 - Real.exp (-T)) • r • outgoing he ω i

theorem reset_eq (T r : ℝ) :
    firstResidual he ω i T r = (lower ω i)ᴴ * (lower ω i - correction he ω i T r 2) := by
  rw [firstResidual,mul_sub,lower_sq,second_step,Matrix.mul_smul,Matrix.mul_smul,
    rising_reset,neg_smul,smul_neg r,neg_neg]

end Charge
end Hubbard.Electron

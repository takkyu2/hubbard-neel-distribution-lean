module

public import Hubbard.Accessible
public import Hubbard.Born

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]
open Current Support
variable (o : Ordering X)

def diagonalWord (l : List X) := (l.map (Current.Z o)).prod

theorem one_Z (x : X) : ‖Current.Z o x‖ ≤ 1 := by
  rw [Z_eq,norm_smul,Complex.norm_ofNat,sz_read,Electron.read]
  have hh (σ : Config (Mode X)) : ‖(zSite σ x:ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact zSite_bound σ x
  exact (mul_le_mul_of_nonneg_left (Bound.diag (by norm_num) hh) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by norm_num)

theorem diagonal_cons (x : X) (l : List X) :
    diagonalWord o (x::l) = Current.Z o x * diagonalWord o l := by simp [diagonalWord]

theorem diagonal_nil : diagonalWord o [] = 1 := by simp [diagonalWord]

theorem diagonal_norm (l : List X) : ‖diagonalWord o l‖ ≤ 1 := by
  induction l with
  | nil => rw [diagonal_nil,norm_one]
  | cons i l ih =>
    rw [diagonal_cons]
    exact (Bound.mul (one_Z o i) ih).trans_eq (one_mul _)

theorem diagonal_comm (x : X) (l : List X) :
    Commute (Current.Z o x) (diagonalWord o l) := by
  unfold diagonalWord
  apply Commute.list_prod_right
  intro y hy
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
  apply sub_eq_zero.mp
  change bracket (Current.Z o x) (n o z true - n o z false) = 0
  rw [bracket_sub,Z_n,Z_n,sub_self]

theorem diagonal_adj (l : List X) : (diagonalWord o l)ᴴ = diagonalWord o l := by
  induction l with
  | nil => rw [diagonal_nil,Matrix.conjTranspose_one]
  | cons i l ih =>
    have ha : (Current.Z o i)ᴴ = Current.Z o i := by simp only [Current.Z,Matrix.conjTranspose_sub,n_adj]
    rw [diagonal_cons,Matrix.conjTranspose_mul,ih,ha,(diagonal_comm o i l).eq]

theorem diagonal_in {Y : Finset X} {l : List X} (h : ∀ i ∈ l, i ∈ Y) :
    In o Y (diagonalWord o l) := by
  induction l with
  | nil => rw [diagonal_nil]; exact Support.identity _ _
  | cons i l ih =>
    rw [diagonal_cons]
    have hi := h i (by simp)
    exact ((occ o hi true).sub (occ o hi false)).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem diagonal_twist {x y : X} {l : List X} (h : ∀ i ∈ l, i ≠ x ∧ i ≠ y) :
    Commute (Current.twist o x y) (diagonalWord o l) := by
  unfold diagonalWord
  apply Commute.list_prod_right
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact (show Commute (Current.Z o i) (Current.twist o x y) from
    sub_eq_zero.mp (twist_off o (h i hi).1 (h i hi).2)).symm

variable (G : Lattice X) (t u e : ℝ)

theorem diagonal_cost {Ω : Set X} {l : List X} (h : ∀ i ∈ l, i ∈ Ω) :
    Cost (alphabet G o t u e) Ω (diagonalWord o l) l.length 0 1 := by
  induction l with
  | nil =>
    refine ⟨Unit,inferInstance,fun _ => [],fun _ => 1,?_⟩
    simp [speed,value,diagonal_nil]
  | cons i l ih =>
    rw [diagonal_cons,List.length_cons,add_comm l.length]
    have hv := (mark G o t u e (h i (by simp))).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    simpa only [one_mul] using hv

def monomial (x y : X) (l : List X) : Operator X := Current.twist o x y * diagonalWord o l

theorem monomial_adj {x y : X} {l : List X} (h : ∀ i ∈ l, i ≠ x ∧ i ≠ y) :
    (monomial o x y l)ᴴ = -monomial o x y l := by
  rw [monomial,Matrix.conjTranspose_mul,diagonal_adj,twist_adj,mul_neg,(diagonal_twist o h).eq]

theorem monomial_norm (x y : X) (l : List X) : ‖monomial o x y l‖ ≤ 2 :=
  (Bound.mul (twist_bound o x y) (diagonal_norm o l)).trans_eq (mul_one _)

theorem monomial_cost {Ω : Set X} {x y : X} {a : ℕ} {l : List X}
    (ht : 0 < t) (hw : Current.Walk G Ω x y a) (h : ∀ i ∈ l, i ∈ Ω) :
    Cost (alphabet G o t u e) Ω (monomial o x y l) (4*a+1+l.length) (2*a)
      ((4/t)^(2*a)) := by
  simpa only [monomial,add_zero,mul_one] using
    (generate G o t u e ht hw).mul (diagonal_cost o G t u e h)

end Cube
end Record
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]
open Current Support
variable {L : ℕ} (he : Even (L+3)) (t u e : ℝ)
    {H n N k a : ℕ} {c τ r d : ℝ} {Y : Finset (Site L)}

local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "U" => shiba Λ ω

/-- A common mesh for words of different lengths and derivative counts. -/
structure MeshBounds (t u τ r d : ℝ) (H n : ℕ) : Prop where
  repulsive : 0 < u
  radius : 0 < r
  time : 4*H*r*Support.rate t u ≤ 1/2
  cell : 4*|u| * r ≤ 1/2
  step : 0 < τ
  increment : τ < d
  range : (n:ℝ)*d < r

theorem of_cost (par : MeshBounds t u τ r d H n)
    {P : Operator (Site L)} (hs : In ω Y P) (ha : Pᴴ = -P)
    (hp : Cost (alphabet Λ ω t u e) Y P N k c) (hN : N ≤ H) :
    Accessible Λ t u e τ (H*n) Y P
      (‖P‖ + expense N k n u τ c) (precision N k n u τ c r d) := by
  refine ⟨hs,ha,?_⟩
  have hu := shiba_gate Λ ω
  have hg := hp.gate hu.adj
  simp only [← gen_eq,move_back hu] at hg
  exact (padded he t u e par.repulsive hg hN par.radius par.time par.cell
    par.step par.increment par.range).weaken (add_le_add (act_bound hu.adj _) le_rfl) le_rfl

theorem monomial_test (par : MeshBounds t u τ r d H n)
    {x y : Site L} {l : List (Site L)}
    (ht : 0 < t) (hw : Current.Walk Λ Y x y a)
    (h : ∀ i ∈ l, i ∈ Y ∧ i ≠ x ∧ i ≠ y) (hN : 4*a+1+l.length ≤ H) :
    Accessible Λ t u e τ (H*n) Y (monomial ω x y l)
      (2 + expense (4*a+1+l.length) (2*a) n u τ ((4/t)^(2*a)))
      (precision (4*a+1+l.length) (2*a) n u τ ((4/t)^(2*a)) r d) := by
  obtain ⟨hx,hy,_⟩ := ends Λ hw
  have hs := (twist_in ω (Y:=Y) hx hy).mul (diagonal_in ω (l:=l) fun i hi => (h i hi).1)
  have ha := monomial_adj ω (l:=l) fun i hi => (h i hi).2
  have hp := monomial_cost ω Λ t u e ht hw (l:=l) fun i hi => (h i hi).1
  exact (of_cost he t u e par hs ha hp hN).widen (add_le_add (monomial_norm ..) le_rfl) le_rfl

end Cube
end Record
end Hubbard.Electron

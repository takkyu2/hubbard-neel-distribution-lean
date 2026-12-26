module

public import Hubbard.Diagonal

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
open Current


/-- Real or imaginary part of a diagonal matrix. -/
def component (im : Bool) (P : Operator X) :=
  if im then (-(Complex.I)/2) • (P-Pᴴ) else (1/2:ℂ) • (P+Pᴴ)

def coordinate (im : Bool) (z : ℂ) : ℝ := if im then z.im else z.re

theorem coordinate_bound (im : Bool) (z : ℂ) : |coordinate im z| ≤ ‖z‖ := by
  cases im
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

theorem coordinate_recombine (im : Bool) (z : ℂ) :
    (coordinate im z:ℂ) =
      if im then -Complex.I/2*(z-conj z) else 1/2*(z+conj z) := by
  cases im <;> apply Complex.ext <;> simp [coordinate,Complex.mul_re,Complex.mul_im,
    div_eq_mul_inv] <;> ring

theorem component_sum {I : Type} [Fintype I] (o : Ordering X) (im : Bool) (l : I → List X) (a : I → ℂ) :
    component im (∑ i, a i • diagonalWord o (l i)) =
      ∑ i, (coordinate im (a i):ℂ) • diagonalWord o (l i) := by
  simp only [component,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    diagonal_adj,Complex.star_def,coordinate_recombine]
  cases im <;> simp only [ite_true,Bool.false_eq_true,ite_false,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← sub_smul,← add_smul,
    Finset.smul_sum,smul_smul]

theorem component_diag (im : Bool) (a : Config (Mode X) → ℂ) :
    component (X:=X) im (Matrix.diagonal a) =
      Electron.read (fun σ => coordinate im (a σ)) := by
  ext σ ρ
  by_cases h : σ = ρ
  · subst ρ
    simp only [component,Electron.read,coordinate_recombine]
    cases im <;> simp [Matrix.diagonal]
  cases im <;> simp [component,Electron.read,Matrix.diagonal,h,Ne.symm h]

def away (Y : Finset X) (x y : X) : Set X := {i | i ∈ Y ∧ i ≠ x ∧ i ≠ y}

variable {G : Lattice X} {Y : Finset X} {H m d : ℕ} {x y : X}
    {A : ℝ} {P : Operator X}

theorem FamilyCost.attach (hxy : Current.Walk G Y x y d) (im : Bool)
    (hp : Polynomial (spinOrder X) (away Y x y) P m A) (hn : 4*d+1+m ≤ H) :
    FamilyCost G Y H A (Current.twist (spinOrder X) x y * component im P) := by
  obtain ⟨I,F,l,a,hl,ha,rfl⟩ := hp
  refine ⟨I,F,fun _ => x,fun _ => y,fun _ => d,l,fun i => coordinate im (a i),
    fun _ => hxy,fun i => (hl i).2,fun i => (Nat.add_le_add_left (hl i).1 _).trans hn,?_,?_⟩
  · exact (Finset.sum_le_sum fun i _ => coordinate_bound _ _).trans ha
  rw [component_sum,Finset.mul_sum]
  simp only [monomial,mul_smul_comm]

theorem FamilyCost.mix {I : Type} [Fintype I] {Z : I → Operator X} {w : I → ℝ}
    (hp : ∀ i, FamilyCost G Y H (w i) (Z i)) (c : I → ℝ)
    (hw : ∑ i, |c i| * w i ≤ A) : FamilyCost G Y H A (∑ i, (c i:ℂ) • Z i) := by
  unfold FamilyCost at hp
  choose J F x y d l a hxy hl hn ha hZ using hp
  refine ⟨Σ i, J i,inferInstance,fun i => x i.1 i.2,fun i => y i.1 i.2,
    fun i => d i.1 i.2,fun i => l i.1 i.2,fun i => c i.1*a i.1 i.2,
    fun i => hxy _ _,fun i => hl _ _,fun i => hn _ _,?_,?_⟩
  · rw [Fintype.sum_sigma]
    apply le_trans _ hw
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [abs_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ha i) (abs_nonneg _)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hZ i,Finset.smul_sum]
  simp only [Complex.ofReal_mul,smul_smul]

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
open Current

namespace Polynomial

theorem prod {o : Ordering X} {S : Set X} {J : Type}
    (f : J → Operator X) (v : J → ℝ) (m : ℕ) (l : List J)
    (hf : ∀ j ∈ l, Polynomial o S (f j) m (v j)) :
    Polynomial o S (l.map f).prod (m*l.length) (l.map v).prod := by
  induction l with
  | nil => simpa using identity o S
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,List.length_cons,
      Nat.mul_succ,add_comm (m*l.length)]
    exact (hf i (by simp)).mul (ih fun j hj => hf j (List.mem_cons_of_mem _ hj))

structure Extra (X : Type) where
  site : X
  a : ℂ
  up : ℂ
  down : ℂ

structure Phase (X : Type) where
  site : X
  a : ℝ
  c : ℝ

def Extra.op (o : Ordering X) (e : Extra X) := specialSite o e.site e.a e.up e.down
def Extra.cost (e : Extra X) := ‖e.a‖+‖e.up‖+‖e.down‖
def Phase.op (o : Ordering X) (e : Phase X) := ordinary o e.site e.a e.c
def Phase.cost (e : Phase X) := |e.a|+|e.c|/2

def diagonalFactors (o : Ordering X) (q : List (Extra X)) (l : List (Phase X)) :=
  (q.map (Extra.op o)).prod * (l.map (Phase.op o)).prod

def weight (q : List (Extra X)) (l : List (Phase X)) : ℝ :=
  (q.map Extra.cost).prod * (l.map Phase.cost).prod

theorem expand (o : Ordering X) {S : Set X} {q : List (Extra X)} {l : List (Phase X)}
    (hq : ∀ i ∈ q, i.site ∈ S) (hl : ∀ i ∈ l, i.site ∈ S) :
    Polynomial o S (diagonalFactors o q l) (2*q.length+l.length) (weight q l) := by
  have hp := prod (Extra.op o) Extra.cost 2 q
    (fun i hi => special_cost o (hq i hi) i.a i.up i.down)
  have ht := prod (Phase.op o) Phase.cost 1 l
    (fun i hi => ordinary_cost o (hl i hi) i.a i.c)
  rw [one_mul] at ht
  exact hp.mul ht

theorem attach {G : Lattice X} {Y : Finset X} {H d : ℕ} {x y : X} {q : List (Extra X)}
    {l : List (Phase X)} (im : Bool) (hw : Current.Walk G Y x y d)
    (hq : ∀ i ∈ q, i.site ∈ away Y x y) (hl : ∀ i ∈ l, i.site ∈ away Y x y)
    (hn : 4*d+1+(2*q.length+l.length) ≤ H) :
    FamilyCost G Y H (weight q l)
      (Current.twist (spinOrder X) x y * component im (diagonalFactors (spinOrder X) q l)) :=
  FamilyCost.attach hw im (expand _ hq hl) hn

end Polynomial
end Cube
end Record
end Hubbard.Electron

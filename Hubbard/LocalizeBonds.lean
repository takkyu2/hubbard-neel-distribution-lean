module

public import Hubbard.LocalizeFrame

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange
namespace IMS
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {Y : Finset X} {A B : Operator X} {t u e : ℝ}
    {p q : Config X} {f g : Config X → ℝ} {ι : Type} [Fintype ι]

namespace Frame
variable (D : Frame o) (v : Ket X)

variable {F : Config X → Config X → ℝ}

theorem element_remote (h : ¬Step i j p q) :
    D.element v (transfer o i j) p q = 0 := by simp [element,D.sparse h,ev]

theorem pair_edge (i j : X) (F : Config X → Config X → ℝ) :
    D.pair v (transfer o i j) F =
      ∑ p, ∑ q ∈ options i j p, F p q * D.element v (transfer o i j) p q := by
  apply Finset.sum_congr rfl
  intro p _
  rw [options,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  split
  · rfl
  next h => rw [D.element_remote v h,mul_zero]

theorem pair_off (hF : ∀ p, F p p = 0) (A : Operator X) (hc : ∀ p, Commute (D.P p) A) :
    D.pair v A F = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  by_cases h : p=q
  · subst q;rw [hF,zero_mul]
  rw [D.element_diag v hc h,mul_zero]

theorem pair_diff (A B : Operator X) (F : Config X → Config X → ℝ) :
    D.pair v (A-B) F = D.pair v A F - D.pair v B F := by
  simp only [pair,element,mul_sub,sub_mul,ev_sub,Complex.sub_re,Finset.sum_sub_distrib]

theorem pair_smul (t : ℝ) (A : Operator X) (F : Config X → Config X → ℝ) :
    D.pair v ((t:ℂ) • A) F = t * D.pair v A F := by
  simp only [pair,D.element_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_left_comm ..

theorem pair_sum (A : ι → Operator X) (F : Config X → Config X → ℝ) :
    D.pair v (∑ a, A a) F = ∑ a, D.pair v (A a) F := by
  simp only [pair,element,Finset.mul_sum,Finset.sum_mul,ev_sum,Complex.re_sum]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

theorem pair_shifted (G : Lattice X) (t u e : ℝ) (hF : ∀ p, F p p = 0) :
    D.pair v (Current.shifted G o t u e) F =
      -(t * ∑ a : Edge X, D.pair v (transfer o a.1 (tip G a)) F) := by
  have h₁ : ∀ p, Commute (D.P p) ((↑u/2:ℂ) • (∑ i : X, bad i)) :=
    fun p => (Commute.sum_right _ _ _ fun i _ => D.defects p i).smul_right _
  have h₂ : ∀ p, Commute (D.P p) ((e:ℂ) • (1:Operator X)) :=
    fun p => (Commute.one_right _).smul_right _
  rw [← Cut.retained_empty]
  simp only [Cut.retained,Finset.notMem_empty,or_self,ite_false,D.pair_diff,D.pair_off v hF _ h₁,
    D.pair_off v hF _ h₂,D.pair_smul,D.pair_sum,zero_sub,sub_zero]

end Frame

end IMS
end Hubbard.Electron

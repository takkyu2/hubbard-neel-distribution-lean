module

public import Hubbard.RecordFrame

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

namespace Coin
variable {x y : ι → Bool → ℝ} {f g : ι → ℝ} {a b : ℝ}

def root (x : ι → Bool → ℝ) (p : Config ι) := ∏ i, x i (p i)

def Stochastic (x : ι → Bool → ℝ) :=
  (∀ i a, 0 ≤ x i a) ∧ ∀ i, ∑ a, x i a ^ 2 = 1

theorem scalar (x y : ι → Bool → ℝ) :
    ∑ p, root x p * root y p = ∏ i, ∑ a, x i a * y i a := by
  rw [Fintype.prod_sum (κ:=fun _ : ι => Bool) (fun i a => x i a * y i a)]
  simp only [root,Finset.prod_mul_distrib]

theorem total (h : Stochastic x) : ∑ p, root x p ^ 2 = 1 := by
  have hs := scalar x x
  simp only [← pow_two,h.2,Finset.prod_const_one] at hs
  exact hs

theorem marginal (h : Stochastic x) (i : ι) :
    ∑ p : Config ι, (if p i then root x p^2 else 0) = x i true ^ 2 := by
  let y (j : ι) (a : Bool) := if j=i then if a then x j a else 0 else x j a
  have hu (p : Config ι) : root y p = if p i then root x p else 0 := by
    unfold root
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ (fun j => x j (p j))
      (Finset.mem_univ i)]
    have he : ∏ j ∈ Finset.univ.erase i, y j (p j) =
        ∏ j ∈ Finset.univ.erase i, x j (p j) :=
      Finset.prod_congr rfl fun j hj => by simp [y,(Finset.mem_erase.mp hj).1]
    rw [he];cases hp : p i <;> simp [y]
  have hi (j) (hj : j ≠ i) : ∑ a, y j a * x j a = 1 := by
    simp only [y,hj,ite_false,← pow_two,h.2]
  have hs := scalar y x
  rw [Finset.prod_eq_single i (fun j _ hj => hi j hj) (by simp)] at hs
  simp only [hu,ite_mul,zero_mul,← pow_two] at hs
  simpa [y,Fintype.sum_bool,pow_two] using hs

omit [Fintype ι] in
theorem union (ha : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ 1) (s : Finset ι) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1-f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    have hs : 0 ≤ ∑ j ∈ s, (1-f j) := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hb j)
    have h := (mul_le_mul_of_nonneg_left ih (ha i)).trans (mul_le_of_le_one_left hs (hb i))
    linarith

theorem hilbert {α : Type} [Fintype α] {a b : α → ℝ}
    (ha : ∑ i, a i^2 = 1) (hb : ∑ i, b i^2 = 1) :
    ∑ i, (a i - b i)^2 = 2 * (1 - ∑ i, a i * b i) := by
  simp only [sub_sq,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,ha,hb,← Finset.mul_sum]
  ring

theorem distance (hx : Stochastic x) (hy : Stochastic y) :
    ∑ p, (root x p - root y p)^2 ≤ ∑ i, ∑ a, (x i a - y i a)^2 := by
  have hh (i) : ∑ a, (x i a - y i a)^2 = 2*(1-∑ a, x i a * y i a) :=
    hilbert (hx.2 i) (hy.2 i)
  have hl (i) : 0 ≤ ∑ a, x i a * y i a :=
    Finset.sum_nonneg fun a _ => mul_nonneg (hx.1 i a) (hy.1 i a)
  have hu (i) : ∑ a, x i a * y i a ≤ 1 := by
    have hb : 0 ≤ ∑ a, (x i a-y i a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hh i]
  simp only [hh,← Finset.mul_sum,hilbert (total hx) (total hy),scalar]
  exact mul_le_mul_of_nonneg_left (union hl hu _) (by norm_num)

end Coin

end IMS
end Hubbard.Electron

module

public import Hubbard.IndependentCoins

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

def complement (a : ℝ) := Real.sqrt (1-a^2)
def site (a : ℝ) (s : Bool) := if s then a else complement a
def Valid (a : ℝ) := 0 ≤ a ∧ a^2 ≤ 1/2

theorem Valid.rest (h : Valid a) : complement a ^ 2 = 1-a^2 :=
  Real.sq_sqrt (by linarith [h.2])

theorem Valid.pos (h : Valid a) : 0 < complement a :=
  Real.sqrt_pos.mpr (by linarith [h.2])

theorem Valid.le_rest (h : Valid a) : a ≤ complement a := by nlinarith [h.rest,h.2,h.pos]

theorem Valid.lipschitz (h : Valid a) (k : Valid b) :
    |complement a - complement b| ≤ |a-b| := by
  apply le_of_mul_le_mul_right _ (add_pos h.pos k.pos)
  rw [← abs_of_pos (add_pos h.pos k.pos),← abs_mul,mul_comm (_-_) (_+_),← sq_sub_sq,h.rest,k.rest,
    show 1-a^2-(1-b^2) = -(a^2-b^2) by ring,abs_neg,sq_sub_sq,mul_comm (_+_) (_-_),abs_mul,
    abs_of_pos (add_pos h.pos k.pos),abs_of_nonneg (add_nonneg h.1 k.1)]
  exact mul_le_mul_of_nonneg_left (add_le_add h.le_rest k.le_rest) (abs_nonneg _)

theorem Valid.bound (h : Valid a) (k : Valid b) :
    ∑ s, (site a s - site b s)^2 ≤ 2 * (a-b)^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.lipschitz k) 2
  rw [sq_abs,sq_abs] at hh
  simp only [Fintype.sum_bool,site,ite_true,Bool.false_eq_true,ite_false]
  linarith

omit [Fintype ι] in
theorem admissible (h : ∀ i, Valid (f i)) : Stochastic (fun i => site (f i)) := by
  constructor
  · intro i a
    cases a
    · exact (h i).pos.le
    exact (h i).1
  intro i
  rw [Fintype.sum_bool]
  change (f i)^2 + complement (f i)^2 = 1
  rw [(h i).rest]
  ring

def factors (w : ι → ℝ) := root (fun i => site (w i))

theorem normalized (h : ∀ i, Valid (f i)) : ∑ p, factors f p ^ 2 = 1 :=
  total (admissible h)

theorem select (h : ∀ i, Valid (f i)) (i : ι) :
    ∑ p : Config ι, (if p i then factors f p^2 else 0) = (f i)^2 :=
  marginal (admissible h) i

theorem cost (h : ∀ i, Valid (f i)) (k : ∀ i, Valid (g i)) :
    ∑ p, (factors f p - factors g p)^2 ≤ 2*∑ i, (f i-g i)^2 := by
  refine (distance (admissible h) (admissible k)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h i).bound (k i)

end Coin

end IMS
end Hubbard.Electron

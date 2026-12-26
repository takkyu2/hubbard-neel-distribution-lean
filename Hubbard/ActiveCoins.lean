module

public import Hubbard.DecisionLaw

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
namespace Hubbard.Electron
open Fermion Exchange Charge Record
namespace Readout
open Rotations IMS IMS.Frame
variable {X ι κ : Type} [Fintype ι] {l l' : ι → Space X → ℝ} {s : Space X → ℝ}
    {Y : ι → Finset X} {a : ι → ℝ} {B H W b C : ℝ} {S : Finset X}
    {D : κ → Space X → ℝ} {A A' : Finset ι} {U : Finset κ} {M : ι → Finset κ}
    {r : Space X}

def exchangeOn (A : Finset ι) (z : Config ι × Config ι) : Config ι × Config ι :=
  (fun i => if i ∈ A then z.2 i else z.1 i,
   fun i => if i ∈ A then z.1 i else z.2 i)

omit [Fintype ι] in
theorem exchange_inv (A : Finset ι) : Function.Involutive (exchangeOn A) := by
  intro z
  ext i <;> by_cases hi : i ∈ A <;> simp [exchangeOn,hi]

theorem exchange_weight (h : ∀ i ∈ A, l i r = l' i r) (z : Config ι × Config ι) :
    choiceWeight l (exchangeOn A z).1 r ^ 2 * choiceWeight l' (exchangeOn A z).2 r ^ 2 =
      choiceWeight l z.1 r ^ 2 * choiceWeight l' z.2 r ^ 2 := by
  simp only [← mul_pow,choiceWeight,Coin.root,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ A
  · simp only [exchangeOn,ite_eq_left hi,h i hi,mul_comm]
  simp only [exchangeOn,ite_eq_right hi]

theorem decisions_irrel {F : Config ι → Space X → ℝ}
    (h : ∀ i ∈ A, l i r = l' i r)
    (hf : ∀ σ τ : Config ι, (∀ i ∈ A, σ i = τ i) → F σ r = F τ r) :
    decisions l F r = decisions l' F r := by
  let f (z : Config ι × Config ι) := choiceWeight l z.1 r ^ 2 * choiceWeight l' z.2 r ^ 2 * F z.1 r
  let e : Equiv.Perm (Config ι × Config ι) := ⟨_,_,exchange_inv A,exchange_inv A⟩
  have he : (∑ z, f z) = decisions l F r := by
    simp only [Fintype.sum_prod_type,f,← sum_mul,← mul_sum,choice_total,mul_one,decisions]
  have hh (z : Config ι × Config ι) :
      f (e z) = choiceWeight l z.1 r ^ 2 * (choiceWeight l' z.2 r ^ 2 * F z.2 r) := by
    change f (exchangeOn A z) = _
    unfold f
    rw [exchange_weight h,hf _ z.2 (by intro i hi;simp [exchangeOn,hi]),mul_assoc]
  rw [← he,← Equiv.sum_comp e f]
  simp only [hh,Fintype.sum_prod_type,← mul_sum,← sum_mul,choice_total,one_mul,decisions]

theorem decisions_sum {α : Type} (l : ι → Space X → ℝ)
    (F : α → Config ι → Space X → ℝ) (T : Finset α) (r : Space X) :
    decisions l (fun σ y => ∑ z ∈ T, F z σ y) r = ∑ z ∈ T, decisions l (F z) r := by
  simp only [decisions,mul_sum]
  exact sum_comm

theorem decisions_pay (l : ι → Space X → ℝ) (A : Finset ι) (v : ι → ℝ) (r : Space X) :
    decisions l (fun σ _ => ∑ j ∈ A with σ j, v j) r = ∑ j ∈ A, v j * probability (l j r) := by
  simp only [sum_filter,decisions,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← choice_marginal l r j,mul_sum]
  exact sum_congr rfl fun σ _ => by split <;> simp [mul_comm]

theorem decisions_abs (l : ι → Space X → ℝ) (F : Config ι → Space X → ℝ) (r : Space X) :
    |decisions l F r| ≤ decisions l (fun σ y => |F σ y|) r := by
  unfold decisions
  refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun σ _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]

end Readout
end Hubbard.Electron

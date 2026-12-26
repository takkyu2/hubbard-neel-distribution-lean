module

public import Hubbard.ReplaceMode
public import Hubbard.ChargeTree

@[expose] public section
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
abbrev Path (L : ℕ) := List (Letter (Site L))



theorem mode_gap (w : Path L) : 1/2 ≤ |(depth w:ℝ)/2| := by
  have hd : Odd (depth w) := by
    induction w with
    | nil => exact ⟨-1,by norm_num [depth]⟩
    | cons a w ih => exact (even_height a.2).add_odd ih
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hn : depth w ≠ 0 := by obtain ⟨k,hk⟩ := hd;omega
  exact_mod_cast Int.one_le_abs hn

def tree (i : Site L) (b : ℝ) : ChargeFlow.Tree (Path L) where
  mode w := (depth w:ℝ)/2
  gap := mode_gap
  children w := (choices he i w).image (fun a => a::w)
  degree w := w.length
  step w v hv := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    exact List.length_cons
  weight w := |b| ^ w.length
  nonneg w := by positivity

def price (b : ℝ) (q : ℕ) : ℝ := (12 + 24*(q:ℝ)) * |b|

theorem price_nonneg (b : ℝ) (q : ℕ) : 0 ≤ price b q := by unfold price;positivity

theorem child_sum {E : Type*} [AddCommMonoid E] (i : Site L) (b : ℝ)
    (w : Path L) (f : Path L → E) :
    ∑ v ∈ (tree he i b).children w, f v = ∑ a ∈ choices he i w, f (a::w) := by
  exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).1)

theorem tree_cost (i : Site L) (b : ℝ) (q : ℕ) : (tree he i b).Cost q (price b q) := by
  intro w hw
  change w.length < q at hw
  have h : ((choices he i w).card:ℝ) ≤ 12 + 24*(q:ℝ) := by
    have : (choices he i w).card ≤ 12 + 24*q := (choices_bound he i w).trans (by omega)
    exact_mod_cast this
  rw [child_sum]
  simp only [tree,List.length_cons,pow_succ,Finset.sum_const,nsmul_eq_mul,price]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

variable (ω : Ordering (Site L)) (i : Site L)

def correction (T r : ℝ) (q : ℕ) : Operator (Site L) :=
  (tree he i 24).predict T r (nested ω Λ i) q [] T

variable {T r ε b : ℝ} {q : ℕ}

theorem correction_bound (hr : |r| * price 24 q ≤ 1/4) (ht : 0 ≤ T) :
    ‖correction he ω i T r q‖ ≤ 4 * (|r| * price 24 q) := by
  have h := Tree.negative_bound (v:=nested ω Λ i) (n:=q) (i:=[])
    (tree_cost he i 24 q) (price_nonneg ..) hr
    (fun w _ _ => by simpa [tree,abs_of_pos (by norm_num : (0:ℝ)<24)] using nested_bound ω Λ i w)
    (by simp [tree]) (by norm_num [tree,depth]) T ⟨ht,le_rfl⟩
  simpa only [correction,tree,List.length_nil,pow_zero,mul_one] using h

theorem predict_base (b : ℝ) (T r : ℝ) (q : ℕ) (w : Path L) :
    (tree he i b).predict T r (nested ω Λ i) q w =
      (tree he i 24).predict T r (nested ω Λ i) q w := by
  induction q generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Tree.predict,Tree.predict]
    rw [funext ih]
    rfl

end Charge
end Hubbard.Electron

module

public import Hubbard.ElectronicMesh

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}

def pairing (S : Finset X) (w : X → ℝ) (τ : X → X) (a b : X → ℝ) :=
  ∑ z ∈ S, w z * (b (τ z) - a z)

structure Current (S : Finset X) (w : X → ℝ) (τ : X → X) (locked : Prop) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  unit : ∀ z ∈ S, |w z| ≤ 1
  support : ∀ z ∈ S, τ z ∉ S → w z = 0
  weak : ∀ a b : X → ℝ, (locked → a = b) →
    |pairing S w τ a b| ≤ δ * ∑ z ∈ S, (|a z| + |b z|)

def keep (R : Finset X) (a : X → ℝ) (z : X) := if z ∈ R then a z else 0

def jump (R : Finset X) (w : X → ℝ) (τ : X → X) (b : X → ℝ) (z : X) :=
  w z * (keep R b (τ z) - keep R (fun x => b (τ x)) z)

omit [DecidableEq X] in
theorem pairing_balance (f g a b : X → ℝ) :
    pairing S w τ f g - pairing S w τ a b =
      pairing S w τ (f-a) (g-b) := by
  simp only [pairing,← sum_sub_distrib,Pi.sub_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem pairing_cut (hr : R ⊆ S) (a b : X → ℝ) :
    pairing S w τ (keep R a) (keep R b) =
      ∑ z ∈ S, jump R w τ b z + pairing R w τ a b := by
  have hu : S.filter (· ∈ R) = R := filter_mem_eq_inter.trans (inter_eq_right.mpr hr)
  unfold pairing
  conv_rhs => rhs; rw [← hu, sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold jump keep
  by_cases hz : z ∈ R <;> simp only [hz,ite_true,ite_false] <;> ring

def wall (S R : Finset X) (τ : X → X) :=
  S.filter fun z => τ z ∈ S ∧ ¬(z ∈ R ↔ τ z ∈ R)

theorem Current.jump_le (h : Current S w τ locked δ) (z : X) (hz : z ∈ S) :
    |jump R w τ b z| ≤ if z ∈ wall S R τ then |b (τ z)| else 0 := by
  by_cases hs : τ z ∈ S
  · have hh := mul_le_of_le_one_left (abs_nonneg (b (τ z))) (h.unit z hz)
    by_cases h₁ : z ∈ R <;> by_cases h₂ : τ z ∈ R <;>
      simp [jump,keep,wall,hz,h₁,h₂,hs,abs_mul,hh]
  simp [jump,h.support z hz hs,wall,hs]

theorem Current.jumps (h : Current S w τ locked δ) (b : X → ℝ) :
    |∑ z ∈ S, jump R w τ b z| ≤ ∑ z ∈ wall S R τ, |b (τ z)| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (h.jump_le (R:=R) (b:=b))).trans_eq
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show wall S R τ ⊆ S from filter_subset _ _)]

end Hubbard.Flux

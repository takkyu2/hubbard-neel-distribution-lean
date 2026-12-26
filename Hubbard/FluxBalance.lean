module

public import Hubbard.DiscreteFlux

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}

structure Match (S R P : Finset X) (f a : X → ℝ) (C M : ℝ) : Prop where
  small : ∀ z ∈ S, |f z| ≤ C
  big : ∀ z ∈ S, |a z| ≤ M
  agree : ∀ z ∈ R, z ∉ P → f z = a z

theorem Match.sum (hf : Match S R P f a C M) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    (∑ z ∈ S, |(f-keep R a) z|) ≤ (S \ R).card*C + (S ∩ P).card*(C+M) := by
  have hh (z) (hz : z ∈ S) : |(f-keep R a) z| ≤
      (if z ∉ R then C else 0) + if z ∈ P then C+M else 0 := by
    have hd := hf.small z hz
    have hb := (abs_sub (f z) (a z)).trans (add_le_add hd (hf.big z hz))
    simp only [Pi.sub_apply,keep]
    by_cases hr : z ∈ R
    · by_cases hp : z ∈ P
      · simpa [hr,hp] using hb
      simp [hr,hp,hf.agree z hr hp]
    by_cases hp : z ∈ P <;> simp [hr,hp] <;> linarith
  apply (sum_le_sum hh).trans_eq
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter]
  have he : S.filter (· ∉ R) = S \ R := by ext;simp
  simp [he,mul_add]



theorem sum_sparse (hc : 0 ≤ C)
    (hs : ∀ z ∈ S, z ∉ P → |f z| ≤ C) (ht : ∀ z ∈ S, |f z| ≤ M) :
    (∑ z ∈ S, |f z|) ≤ S.card*C + (S ∩ P).card*M := by
  have hh (z) (hz : z ∈ S) : |f z| ≤ C + if z ∈ P then M else 0 := by
    by_cases hp : z ∈ P
    · rw [ite_eq_left hp]
      linarith [ht z hz]
    rw [ite_eq_right hp,add_zero]
    exact hs z hz hp
  apply (sum_le_sum hh).trans_eq
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter]
  simp

theorem Current.balance (h : Current S w τ locked δ) (hr : R ⊆ S)
    (hc : 0 ≤ C) (hm : 0 ≤ M)
    (hf : Match S R P f a C M) (hg : Match S R P g b C M)
    (hl : locked → f = g ∧ a = b) (hb : ∀ z ∈ wall S R τ, z ∉ P → |b (τ z)| ≤ C) :
    |pairing S w τ f g - pairing R w τ a b| ≤
      δ * (2*((S \ R).card*C + (S ∩ P).card*(C+M))) +
        ((wall S R τ).card*C + (wall S R τ ∩ P).card*M) := by
  have h₀ := h.weak (f-keep R a) (g-keep R b)
    (fun he => by rw [(hl he).1,(hl he).2])
  rw [← pairing_balance,pairing_cut hr,sum_add_distrib] at h₀
  have h₁ := (h.jumps (R:=R) b).trans <| sum_sparse (f:=fun z => b (τ z)) hc hb
    (fun z hz => hg.big _ (mem_filter.mp hz).2.1)
  rw [show pairing S w τ f g - pairing R w τ a b =
    (pairing S w τ f g - ((∑ z ∈ S, jump R w τ b z) + pairing R w τ a b)) +
    (∑ z ∈ S, jump R w τ b z) by ring]
  refine (abs_add_le _ _).trans (add_le_add (h₀.trans ?_) h₁)
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hf.sum hc hm) (hg.sum hc hm)) h.pos

end Hubbard.Flux

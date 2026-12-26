module

public import Hubbard.FluxBalance

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}

def cost (S R P E : Finset X) (τ : X → X) (δ C M ε : ℝ) :=
  δ * (2*((S \ R).card*C + (S ∩ P).card*(C+M))) +
    ((wall S R τ).card*C + (wall S R τ ∩ P).card*M) +
    (R.card*ε + (R ∩ E).card*(3*M))

theorem Current.restore (h : Current S w τ locked δ) (hr : R ⊆ S)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (he : 0 ≤ ε)
    (hf : Match S R P f a C M) (hg : Match S R P g b C M)
    (hl : locked → f = g ∧ a = b) (hb : ∀ z ∈ wall S R τ, z ∉ P → |b (τ z)| ≤ C)
    {D : X → ℝ} (hD : ∀ z ∈ R, |D z| ≤ M)
    (hd : ∀ z ∈ R, z ∉ E → |w z * (b (τ z) - a z) - D z| ≤ ε) :
    |pairing S w τ f g - ∑ z ∈ R, D z| ≤ cost S R P E τ δ C M ε := by
  have ht (z) (hz : z ∈ R) : |w z * (b (τ z) - a z) - D z| ≤ 3*M := by
    apply (abs_sub _ _).trans
    by_cases hs : τ z ∈ S
    · rw [abs_mul]
      have hh := (mul_le_of_le_one_left (abs_nonneg (b (τ z) - a z)) (h.unit z (hr hz))).trans
        ((abs_sub _ _).trans (add_le_add (hg.big _ hs) (hf.big _ (hr hz))))
      linarith [hD z hz]
    rw [h.support z (hr hz) hs,zero_mul,abs_zero]
    linarith [hD z hz]
  apply (abs_sub_le _ (pairing R w τ a b) _).trans
  refine add_le_add (h.balance hr hc hm hf hg hl hb) ?_
  rw [pairing,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_sparse he hd ht

theorem wall_union (S U V : Finset X) (τ : X → X) :
    wall S (S \ (U ∪ V)) τ ⊆ wall S (S \ U) τ ∪ wall S (S \ V) τ := by
  intro z
  simp only [wall,mem_filter,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem wall_cost (S U V P : Finset X) (τ : X → X) :
    (wall S (S \ (U ∪ V)) τ ∩ P).card ≤
      (wall S (S \ U) τ ∩ P).card + (wall S (S \ V) τ).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  obtain ⟨hz,hp⟩ := mem_inter.mp hz
  rcases mem_union.mp (wall_union _ _ _ _ hz) with h|h
  · exact mem_union.mpr (.inl (mem_inter.mpr ⟨h,hp⟩))
  exact mem_union.mpr (.inr h)

end Hubbard.Flux

module

public import Hubbard.RetainedFlux

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}

theorem wall_sdiff (S R U : Finset X) (τ : X → X) :
    wall S (R \ U) τ ⊆ wall S R τ ∪ wall S U τ := by
  intro z
  simp only [wall,mem_filter,Finset.mem_union,Finset.mem_sdiff]
  tauto

theorem more_edges (S R U V : Finset X) (τ : X → X) :
    (wall S (R \ U) τ ∩ V).card ≤ (wall S R τ ∩ V).card + (wall S U τ).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  obtain ⟨h,h'⟩ := mem_inter.mp hz
  rcases mem_union.mp (wall_sdiff S R U τ h) with g|g
  · exact mem_union.mpr (.inl (mem_inter.mpr ⟨g,h'⟩))
  exact mem_union.mpr (.inr g)

theorem more_area (S R U : Finset X) :
    (S \ (R \ U)).card ≤ (S \ R).card + U.card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z
  simp only [Finset.mem_sdiff,Finset.mem_union]
  tauto

def cutPrice (S U : Finset X) (τ : X → X) (δ C M : ℝ) :=
  2*δ*U.card*C + (wall S U τ).card*(C+M)

theorem cutPrice_nn (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hm : 0 ≤ M) :
    0 ≤ cutPrice S U τ δ C M := by
  unfold cutPrice;positivity

theorem charge_cut (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hm : 0 ≤ M) (he : 0 ≤ ε) :
    cost S (R \ U) P E τ δ C M ε ≤ cost S R P E τ δ C M ε + cutPrice S U τ δ C M := by
  have a := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (more_area S R U)) (mul_nonneg hδ hc)
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (wall_sdiff S R U τ)).trans (card_union_le _ _))) hc
  have c := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (more_edges S R U P τ)) hm
  have d := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (show R \ U ⊆ R from sdiff_subset))) he
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show (R \ U) ∩ E ⊆ R ∩ E from inter_subset_inter sdiff_subset Subset.rfl))) hm
  push_cast at a b c
  unfold cost cutPrice
  linarith only [a,b,c,d,e]

theorem charge_union {ι : Type} (T : Finset ι) (D : ι → Finset X)
    (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hm : 0 ≤ M) (he : 0 ≤ ε) :
    cost S (R \ T.biUnion D) P E τ δ C M ε ≤
      cost S R P E τ δ C M ε + ∑ j ∈ T, cutPrice S (D j) τ δ C M := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    have hu : R \ (D j ∪ T.biUnion D) = (R \ T.biUnion D) \ D j := by
      ext z
      simp only [Finset.mem_sdiff,Finset.mem_union]
      tauto
    rw [biUnion_insert,hu,sum_insert hj,add_comm (cutPrice _ _ _ _ _ _),← add_assoc]
    exact (charge_cut hδ hc hm he).trans (add_le_add ih le_rfl)

theorem charge_nn (hδ : 0 ≤ δ) (hc : 0 ≤ C) (hm : 0 ≤ M) (he : 0 ≤ ε) :
    0 ≤ cost S R P E τ δ C M ε := by unfold cost;positivity

end Hubbard.Flux

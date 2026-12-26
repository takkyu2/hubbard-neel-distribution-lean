module

public import Hubbard.Focus

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {f g : D → ℂ} {A B : ℝ}
variable {S : Scope X D} {C : D → Prop} {W b σ θ : ℝ}
  {Y : Finset X} {p : D → X → ℝ}

theorem Span.focus (h : Span S C f A)
    (hw : S.bounded W) (hW : 0 ≤ W) (hx : 0 ≤ x) :
    ∃ H : ℂ → D → ℂ, PositivePowers H ∧ H 0 = f ∧
      ∀ θ : ℝ, ∃ g, Focus S θ x g (2*A) ∧ ∀ t, C t →
        ‖H (turn θ) t - g t‖ ≤ tailError S.σ x W A := by
  induction h with
  | zero =>
    refine ⟨_,.const (fun _ => 0),rfl,fun θ => ⟨fun _ => 0,?_,?_⟩⟩
    · rw [mul_zero];exact .zero
    simp [tailError]
  | pair hij h => exact h.focus hij hw hW hx
  | add _ _ ha hb =>
    obtain ⟨F,hF,rfl,he⟩ := ha
    obtain ⟨G,hG,rfl,hg⟩ := hb
    refine ⟨_,hF.add hG,rfl,fun θ => ?_⟩
    obtain ⟨a,h₁,h₂⟩ := he θ
    obtain ⟨b,h₃,h₄⟩ := hg θ
    refine ⟨_,(h₁.add h₃).mono (mul_add _ _ _).symm.le,fun t ht => ?_⟩
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans
      ((add_le_add (h₂ t ht) (h₄ t ht)).trans_eq (by unfold tailError;ring))
  | mono _ hb ih =>
    obtain ⟨F,hF,rfl,he⟩ := ih
    refine ⟨_,hF,rfl,fun θ => ?_⟩
    obtain ⟨a,h₁,h₂⟩ := he θ
    refine ⟨_,h₁.mono (mul_le_mul_of_nonneg_left hb (by norm_num)),fun t ht =>
      (h₂ t ht).trans ?_⟩
    unfold tailError
    gcongr

def average (N : ℕ) (g : ℕ → D → ℂ) (t : D) := (∑ i ∈ range N, g i t) / N

/-- One common angular grid works throughout any fixed finite family by
taking N sufficiently large. -/
theorem Span.resolve (h : Span S C f A)
    (hw : S.bounded W) (hW : 0 ≤ W) (hx : 0 ≤ x) :
    ∀ᶠ N : ℕ in atTop, ∃ g : ℕ → D → ℂ,
      (∀ i, Focus S (node N i) x (g i) (2*A)) ∧
      ∀ t, C t → ‖f t - average N g t‖ ≤ tailError S.σ x W A := by
  obtain ⟨H,hH,rfl,he⟩ := h.focus hw hW hx
  filter_upwards [eventually_gt_atTop 0,hH.mean] with N hn hm
  choose g hg he' using fun i => he (node N i)
  refine ⟨g,hg,fun t ht => ?_⟩
  rw [← hm t,average,← sub_div,← sum_sub_distrib]
  exact mean_norm hn (fun i _ => he' i t ht)

theorem Focus.mean {g : ℕ → D → ℂ} (h : ∀ i, Focus S (node N i) x (g i) A)
    (hw : S.bounded W) (hW : 0 ≤ W) (hn : 0 < N) (t : D) :
    ‖average N g t‖ ≤ W*A :=
  mean_norm hn fun i _ => (h i).bound hw hW t

def contrastCost (r s n : ℕ) (A B : ℝ) := r * (s * toll n A B)

theorem Panel.Valid.represent {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {P : Panel ι D} {Q : Panel κ D} (hp : P.Valid S C A) (hq : Q.Valid S C B)
    (hp' : ∀ t i, ‖P.x t i‖ ≤ 8) (hq' : ∀ t i, ‖Q.x t i‖ ≤ 8)
    (hc : ∀ j < P.r, ∀ k < Q.r, Cross S C P j Q k n) (hw : S.bounded W)
    (hW : 0 ≤ W) (hx : 0 ≤ x) :
    ∀ᶠ N : ℕ in atTop, ∃ g : ℕ → D → ℂ,
      (∀ i, Focus S (node N i) x (g i) (2 * contrastCost P.r Q.r n A B)) ∧
      ∀ t, C t → ‖Q.primitive t - P.primitive t - average N g t‖ ≤
        (1/2)^P.h * (Q.r*B) + P.r*A * (1/2)^Q.h +
        tailError S.σ x W (contrastCost P.r Q.r n A B) := by
  filter_upwards [(hp.compare hq hc).resolve hw hW hx] with N hh
  obtain ⟨g,hg,he⟩ := hh
  refine ⟨g,hg,fun t ht => ?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ (contrast P Q t) _).trans
  exact add_le_add ((hp.contrast_error hq ht).trans <| add_le_add
    (mul_le_mul_of_nonneg_left (hq.primitive_bound ht (hq' t)) (by positivity))
    (mul_le_mul_of_nonneg_right (hp.primitive_bound ht (hp' t)) (by positivity))) (he t ht)

end Hubbard.Trig

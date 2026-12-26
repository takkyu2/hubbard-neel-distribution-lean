module

public import Hubbard.PatchWave
public import Hubbard.StableLayers

@[expose] public section
noncomputable section
open Classical Finset
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R Q B U V W : Finset X}
    {τ υ : X → X} {F : ℕ → Finset X} {i j n m : ℕ}
variable {Y : Type} {q : X → Y} {A : X → X → Prop} {x y z : X}
variable [DecidableEq Y] {T : Finset X} {b : ℕ}


def touched (T : Finset X) (q : X → Y) (F : ℕ → Finset X) (n : ℕ) :=
  (F n ∩ T).image q

theorem touched_mono (T : Finset X) (q : X → Y) (h : Monotone F) :
    Monotone (touched T q F) :=
  fun _ _ hij => image_mono q (inter_subset_inter (h hij) (Subset.refl _))

theorem touched_bound (T : Finset X) (q : X → Y) (F : ℕ → Finset X) (n : ℕ) :
    (touched T q F n).card ≤ (T.image q).card :=
  card_le_card (image_mono q inter_subset_right)

theorem touched_freeze (h : Layers S B S τ (wave (S \ B) A q z))
    (he : (touched T q (wave (S \ B) A q z) (n+1)).card ≤
      (touched T q (wave (S \ B) A q z) n).card)
    (hx : x ∈ wave (S \ B) A q z (n+1)) (ht : x ∈ T) :
    x ∈ wave (S \ B) A q z n := by
  have hh := eq_of_subset_of_card_le (touched_mono T q h.mono (Nat.le_succ n)) he
  have hc : q x ∈ touched T q (wave (S \ B) A q z) n := by
    rw [hh]
    exact mem_image_of_mem q (mem_inter.mpr ⟨hx,ht⟩)
  obtain ⟨y,hy,heq⟩ := mem_image.mp hc
  exact wave_class (mem_inter.mp hy).1 (wave_subset _ hx) heq.symm

def Separates (S B T W : Finset X) (τ : X → X) (q : X → Y) :=
  ∀ x ∈ S \ B, τ x ∈ S \ B → q x ≠ q (τ x) → x ∉ W → x ∈ T ∧ τ x ∈ T

theorem Separates.fringe_subset (hs : Separates S B T W τ q)
    (h : Layers S B S τ (wave (S \ B) A q z))
    (he : (touched T q (wave (S \ B) A q z) (n+1)).card ≤
      (touched T q (wave (S \ B) A q z) n).card) :
    fringe S B τ (wave (S \ B) A q z) n ⊆ W := by
  intro x hx
  obtain ⟨hc,hb⟩ := mem_sdiff.mp hx
  obtain ⟨_,h₁,h₂⟩ := h.jump n x hc hb
  have hh := (mem_filter.mp hc).2.2
  have hn : q x ≠ q (τ x) := fun e => hh
    ⟨fun hu => wave_class hu (wave_subset _ h₂) e.symm,
      fun hv => wave_class hv (wave_subset _ h₁) e⟩
  by_contra h'
  obtain ⟨hx,hy⟩ := hs x (wave_subset _ h₁) (wave_subset _ h₂) hn h'
  exact hh (iff_of_true (touched_freeze h he h₁ hx) (touched_freeze h he h₂ hy))



theorem wave_choose (z : X) (ha : ∀ x, A x x)
    (ht : ∀ x, A x (τ x) ∧ A (τ x) x) (hv : ∀ x, A x (υ x) ∧ A (υ x) x)
    (hu : Separates S B T U τ q) (hw : Separates S B T V υ q)
    (hb : (T.image q).card ≤ b) (hn : 0 < n) (a : ℕ) :
    ∃ i, a ≤ i ∧ i < a+n+b ∧ n*perimeter S (wave (S \ B) A q z i) τ υ ≤
      U.card + V.card + n*perimeter S B τ υ := by
  have h := wave_layers (S:=S) (B:=B) (q:=q) (z:=z) ha ht
  have g := wave_layers (S:=S) (B:=B) (q:=q) (z:=z) ha hv
  exact choose_plateau (g:=fun i => (touched T q (wave (S \ B) A q z) i).card) h g
    (fun _ _ h' => card_le_card (touched_mono T q h.mono h'))
    (fun i => (touched_bound _ _ _ i).trans hb)
    (fun _ => hu.fringe_subset h) (fun _ => hw.fringe_subset g) hn a



/-- Paths entirely in T use at most as many rounds as there are labels
on T. Only reachability matters, even if the given path backtracks. -/
theorem wave_top (h : Layers S B S τ (wave (S \ B) A q z)) (hz : z ∈ S \ B)
    (ht : T ⊆ S \ B) (hb : (T.image q).card ≤ b)
    (hp : ∀ P : X → Prop, P z → (∀ u, P u → ∀ v ∈ T, A u v → P v) → P x) :
    x ∈ wave (S \ B) A q z b := by
  let g i := (touched T q (wave (S \ B) A q z) i).card
  have hg (i) : g i ≤ b := (touched_bound T q _ i).trans hb
  obtain ⟨i,_,hi,he⟩ := plateau g hg 0
  have hi' : i ≤ b := by have := hg i;omega
  refine h.mono hi' (hp (fun u => u ∈ wave (S \ B) A q z i)
    (h.mono (Nat.zero_le i) (wave_start hz)) ?_)
  exact fun u hu v hv ha => touched_freeze h he (wave_step hu (ht hv) ha) hv


end Hubbard.Flux

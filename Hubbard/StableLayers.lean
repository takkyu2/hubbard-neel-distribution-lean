module

public import Hubbard.LayerSelection

@[expose] public section
noncomputable section
open Classical Finset
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R Q B U V W : Finset X}
    {τ υ : X → X} {F : ℕ → Finset X} {i j n m : ℕ}
variable {g f : ℕ → ℕ} {b : ℕ}


theorem plateau (g : ℕ → ℕ) (hg : ∀ n, g n ≤ b) (a : ℕ) :
    ∃ j, a ≤ j ∧ j + g a ≤ a + g j ∧ g (j+1) ≤ g j := by
  by_contra h
  push Not at h
  have hs (t : ℕ) : t + g a ≤ g (a+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have ht := h (a+t) (by omega) (by omega)
      rw [← add_assoc a t 1]
      omega
  have h₁ := hs (b+1)
  have h₂ := hg (a+(b+1))
  omega

theorem thin_times (hm : Monotone g) (hg : ∀ n, g n ≤ b) (a : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, a ≤ f n ∧ f n ≤ a + n + b ∧ g (f n+1) ≤ g (f n) := by
  choose t ht hs he using plateau g hg
  let f : ℕ → ℕ := Nat.rec (t a) fun _ u => t (u+1)
  have h₀ : f 0 = t a := rfl
  have h₁ (n) : f (n+1) = t (f n+1) := rfl
  have h₂ : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    rw [h₁];exact ht _
  have h₃ (n) : f n ≤ a + n + g (f n) ∧ g (f n+1) ≤ g (f n) := by
    induction n with
    | zero => rw [h₀];exact ⟨by have := hs a;omega,he a⟩
    | succ n ih =>
      rw [h₁]
      have hei : g (f n) ≤ g (f n+1) := hm (Nat.le_succ (f n))
      have h := hs (f n+1)
      exact ⟨by omega,he _⟩
  refine ⟨f,h₂,fun n => ⟨le_trans (by rw [h₀];exact ht a) (h₂.monotone (Nat.zero_le n)),?_,
    (h₃ n).2⟩⟩
  exact (h₃ n).1.trans (Nat.add_le_add_left (hg _) _)



theorem Layers.skip (h : Layers S B W τ F) (hmono : StrictMono f)
    (hu : ∀ j, fringe S B τ F (f j) ⊆ U) :
    Layers S B U τ (F ∘ f) := by
  refine ⟨h.mono.comp hmono.monotone,fun i => h.avoid _,?_⟩
  intro j z hz hb
  have hj : f j+1 ≤ f (j+1) := hmono (Nat.lt_succ_self _)
  obtain ⟨_,h₁,h₂⟩ := h.jump _ _ hz hb
  exact ⟨hu j (mem_sdiff.mpr ⟨hz,hb⟩),h.mono hj h₁,h.mono hj h₂⟩

theorem choose_plateau (h : Layers S B S τ F) (h' : Layers S B S υ F)
    (gm : Monotone g) (gb : ∀ i, g i ≤ b)
    (hu : ∀ i, g (i+1) ≤ g i → fringe S B τ F i ⊆ U)
    (hv : ∀ i, g (i+1) ≤ g i → fringe S B υ F i ⊆ V)
    (hn : 0 < n) (a : ℕ) :
    ∃ i, a ≤ i ∧ i < a + n + b ∧
      n*perimeter S (F i) τ υ ≤ U.card + V.card + n*perimeter S B τ υ := by
  obtain ⟨f,hm,hf⟩ := thin_times gm gb a
  obtain ⟨j,hj,ht⟩ := (h.skip hm (fun i => hu _ (hf i).2.2)).choose
    (h'.skip hm (fun i => hv _ (hf i).2.2)) hn
  exact ⟨f j,(hf j).1,by have := (hf j).2.1;omega,ht⟩


end Hubbard.Flux

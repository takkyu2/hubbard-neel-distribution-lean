module

public import Hubbard.PatchLabels

@[expose] public section
noncomputable section
open Classical Finset
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R Q B U V W : Finset X}
    {τ υ : X → X} {F : ℕ → Finset X} {i j n m : ℕ}
variable {Y : Type} {q : X → Y} {A : X → X → Prop} {x y z : X}
variable {I : Type} {J : Finset I} {D : I → Finset X}
variable {b : ℕ}


def beside (τ υ : X → X) (x y : X) :=
  x = y ∨ τ x = y ∨ τ y = x ∨ υ x = y ∨ υ y = x

def travels (A : X → X → Prop) (T : Finset X) (z x : X) :=
  ∀ P : X → Prop, P z → (∀ u, P u → ∀ v ∈ T, A u v → P v) → P x

omit [DecidableEq X] in
theorem travels.refl (A : X → X → Prop) (T : Finset X) (z : X) : travels A T z z :=
  fun _ hp _ => hp

omit [DecidableEq X] in
theorem travels.step (h : travels A R z x) (hy : y ∈ R) (ha : A x y) :
    travels A R z y := fun P hp hs => hs x (h P hp hs) y hy ha

def eligible (S B : Finset X) (J : Finset I) (D : I → Finset X) :=
  untouched (S \ B) J D

def grow (S B : Finset X) (J : Finset I) (D : I → Finset X)
    (q : X → Y) (τ υ : X → X) (z : X) :=
  wave (S \ B) (beside τ υ) (region J D q) z

structure Patch (S B : Finset X) (J : Finset I) (D : I → Finset X)
    (q : X → Y) (τ υ : X → X) (z : X) (b n : ℕ) (Z : Finset X) : Prop where
  safe : Z ⊆ S \ B
  covers : ∀ x, travels (beside τ υ) (eligible S B J D) z x → x ∈ Z
  paths : Z ⊆ grow S B J D q τ υ z (b+n+b)
  surface : n*perimeter S Z τ υ ≤ (∑ j ∈ J, perimeter S (D j) τ υ) + n*perimeter S B τ υ



theorem select_patch [DecidableEq Y] (J : Finset I) (D : I → Finset X)
    (τ υ : X → X) (hz : z ∈ S \ B) (hb : (S.image q).card ≤ b) (hn : 0 < n) :
    ∃ Z, Patch S B J D q τ υ z b n Z := by
  have ha : ∀ x, beside τ υ x x := fun _ => .inl rfl
  have ht : ∀ x, beside τ υ x (τ x) ∧ beside τ υ (τ x) x :=
    fun _ => ⟨.inr (.inl rfl),.inr (.inr (.inl rfl))⟩
  have hv : ∀ x, beside τ υ x (υ x) ∧ beside τ υ (υ x) x :=
    fun _ => ⟨.inr (.inr (.inr (.inl rfl))),.inr (.inr (.inr (.inr rfl)))⟩
  have h : Layers S B S τ (grow S B J D q τ υ z) := wave_layers ha ht
  have ht' := (region_size S B J D q).trans hb
  obtain ⟨i,hi,hi',hu⟩ := wave_choose z ha ht hv (region_separates S B J D τ q)
    (region_separates S B J D υ q) ht' hn b
  refine ⟨grow S B J D q τ υ z i,h.avoid i,?_,h.mono hi'.le,
    hu.trans (Nat.add_le_add_right (seams_cost ..) _)⟩
  intro x hp
  exact h.mono hi (wave_top h hz sdiff_subset ht' hp)



theorem Patch.propagate {P : ℕ → X → Prop} (p : Patch S B J D q τ υ z b n R)
    (hz : z ∈ S \ B) (h₀ : P 0 z)
    (hs : ∀ i < b+n+b, ∀ u ∈ S \ B, ∀ v ∈ S \ B, beside τ υ u v → P i u → P (i+1) v)
    (hq : ∀ i ≤ b+n+b, ∀ u ∈ S \ B, ∀ v ∈ S \ B,
      region J D q u = region J D q v → P i u → P i v) :
    ∀ x ∈ R, P (b+n+b) x := by
  intro x hx
  apply wave_induction (p.paths hx)
  · exact fun u hu he => hq 0 (Nat.zero_le _) z hz u hu he.symm h₀
  intro i hi u hu v hv h hp y hy he
  exact hq (i+1) hi v hv y hy he.symm (hs i hi u hu v hv h hp)


end Hubbard.Flux

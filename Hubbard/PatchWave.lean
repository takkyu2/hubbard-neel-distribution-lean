module

public import Hubbard.LayerSelection

@[expose] public section
noncomputable section
open Classical Finset
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R Q B U V W : Finset X}
    {τ υ : X → X} {F : ℕ → Finset X} {i j n m : ℕ}
variable {Y : Type} {q : X → Y} {A : X → X → Prop} {x y z : X}


/-- At step zero all eligible points in the root class are reached.
Each later step crosses at most one lattice edge, then takes the entire class. -/
def wave (R : Finset X) (A : X → X → Prop) (q : X → Y) (z : X) :
    ℕ → Finset X
  | 0 => R.filter (fun x => q x = q z)
  | n+1 => R.filter (fun x => ∃ u ∈ wave R A q z n, ∃ v ∈ R, A u v ∧ q x = q v)

omit [DecidableEq X] in
theorem wave_subset (n : ℕ) : wave R A q z n ⊆ R := by
  cases n <;> rw [wave] <;> exact filter_subset ..

omit [DecidableEq X] in
theorem wave_start (hz : z ∈ R) : z ∈ wave R A q z 0 := by simp [wave,hz]

omit [DecidableEq X] in
theorem wave_step (hx : x ∈ wave R A q z n) (hy : y ∈ R) (he : A x y) :
    y ∈ wave R A q z (n+1) := by
  rw [wave]
  exact mem_filter.mpr ⟨hy,x,hx,y,hy,he,rfl⟩

theorem wave_mono (ha : ∀ x, A x x) : Monotone (wave R A q z) := by
  apply monotone_nat_of_le_succ
  exact fun n _ hx => wave_step hx (wave_subset n hx) (ha _)

omit [DecidableEq X] in
theorem wave_class (hx : x ∈ wave R A q z n) (hy : y ∈ R) (he : q y = q x) :
    y ∈ wave R A q z n := by
  cases n with
  | zero => rw [wave] at *;exact mem_filter.mpr ⟨hy,he.trans (mem_filter.mp hx).2⟩
  | succ n =>
    rw [wave] at hx ⊢
    obtain ⟨_,u,hu,v,hv,hc,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,u,hu,v,hv,hc,he.trans hd⟩



theorem wave_layers (ha : ∀ x, A x x) (ht : ∀ x, A x (τ x) ∧ A (τ x) x) :
    Layers S B S τ (wave (S \ B) A q z) := by
  refine ⟨wave_mono ha,wave_subset,?_⟩
  intro n x hx hb
  obtain ⟨h,ht',hne⟩ := mem_filter.mp hx
  have he : x ∈ B ↔ τ x ∈ B := by
    by_contra h'
    exact hb (mem_filter.mpr ⟨h,ht',h'⟩)
  refine ⟨h,?_⟩
  have hm := wave_mono (R:=S \ B) (q:=q) (z:=z) ha (Nat.le_succ n)
  by_cases hy : x ∈ wave (S \ B) A q z n
  · exact ⟨hm hy,wave_step hy (mem_sdiff.mpr ⟨ht',fun hz =>
      (mem_sdiff.mp (wave_subset _ hy)).2 (he.mpr hz)⟩) (ht x).1⟩
  have hu := of_not_not (fun hv => hne (iff_of_false hy hv))
  exact ⟨wave_step hu (mem_sdiff.mpr ⟨h,fun hz =>
    (mem_sdiff.mp (wave_subset _ hu)).2 (he.mp hz)⟩) (ht x).2,hm hu⟩



omit [DecidableEq X] in
theorem wave_induction {P : ℕ → X → Prop} (hx : x ∈ wave R A q z n)
    (h₀ : ∀ u ∈ R, q u = q z → P 0 u)
    (hs : ∀ i < n, ∀ u ∈ R, ∀ v ∈ R, A u v → P i u → ∀ y ∈ R, q y = q v → P (i+1) y) :
    P n x := by
  induction n generalizing x with
  | zero =>
    rw [wave] at hx
    exact h₀ x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  | succ n ih =>
    rw [wave] at hx
    obtain ⟨hy,u,hu,v,hv,hc,hd⟩ := mem_filter.mp hx
    exact hs n (Nat.lt_succ_self _) u (wave_subset _ hu) v hv hc
      (ih hu (fun i hi => hs i (by omega))) x hy hd


end Hubbard.Flux

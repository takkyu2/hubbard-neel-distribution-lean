module

public import Hubbard.Rated

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {ι : Type} {s E T : Finset ι} {i : ι} {d K : ℕ}
  {A B P Q ρ : ℝ} {F H : (ι → ℂ) → ℂ}
variable [Fintype ι] {G D : Type} [AddMonoid G] {χ : G → D → ℂ} {w : G → ℝ}
  {m δ ε σ : ℝ} {z v : ℂ} {u : ι → D → ℝ}

def Robust (K : ℕ) (P Q ρ : ℝ) (F : (ι → ℂ) → ℂ) (A : ℝ) : Prop :=
  ∀ E : Finset ι, E.card ≤ K → Rated E P Q ρ F A

def Admissible (K : ℕ) (m δ : ℝ) (z v : ℂ) (u : ι → ℝ) : Prop :=
  ∃ E : Finset ι, E.card ≤ K ∧ ∀ i ∉ E, Interior m δ z v (u i)

theorem Robust.transport (hr : Rates m M δ ε σ ρ) (h : Law χ w)
    (hf : Robust K (total σ) (total ε * B) ρ F R) (hR : 0 ≤ R)
    (hc : ∀ i, Carrier χ w σ (u i)) (hA : 0 < A) (hB : A < B)
    (ht : ∀ i t, Interior A δ z v (u i t)) :
    ∃ g : D → ℂ, Wiener χ w g (overhead (univ : Finset ι) K * R) ∧
      ∀ t, Admissible K m δ z v (fun i => u i t) → g t = F (fun i => z+(u i t:ℂ)*v) := by
  choose good he hg using fun i => hr.safe z v (hc i)
  choose free he' hg' using fun i => hr.free z v (hc i) hA hB
  let q (J : Finset ι) (t : D) (i : ι) := if i ∈ J then free i t else good i t
  let H (J : Finset ι) (t : D) := F (q J t)
  have hH (J : Finset ι) (_ : J ⊆ univ) (hj : J.card ≤ K) : Wiener χ w (H J) R := by
    refine hf J hj _ _ h (q J) ?_ ?_
    · intro i hi j
      simpa only [q,hi,↓reduceIte] using hg i j
    intro i hi
    simpa only [q,hi,↓reduceIte] using hg' i
  refine ⟨_,extend_bound h hR hH,?_⟩
  intro t hext
  obtain ⟨E,hE,hg₀⟩ := hext
  have hi (i) (_ : i ∈ (univ : Finset ι)) (hi : i ∉ E) (J : Finset ι) :
      H (insert i J) t = H J t := by
    apply congrArg F
    funext j
    by_cases hji : j = i
    · subst j
      simp [q,he' i t (ht i t),he i t (hg₀ i hi)]
    simp [q,hji]
  refine (extend_eq (F:=fun J => H J t) (subset_univ E) hE hi).trans (congrArg F ?_)
  funext i
  by_cases hh : i ∈ E
  · simp [q,hh,he' i t (ht i t)]
  simp [q,hh,he i t (hg₀ i hh)]

omit [Fintype ι] in
theorem Robust.eval (hf : Robust K P Q ρ F R) (hP : 1 ≤ P) {z : ι → ℂ}
    (hk : E.card ≤ K) (hz : ∀ i ∉ E, ‖z i‖ ≤ ρ) (h' : ∀ i ∈ E, ‖z i‖ ≤ Q) :
    ‖F z‖ ≤ R := (hf E hk).point hP hz h'

omit [AddMonoid G] in
theorem Robust.limited {X : Type} {Y : Finset X} {f : D → X → ℝ} {b : ℝ}
    (hr : Rates m M δ ε σ ρ)
    (hf : Robust K (total σ) (total ε * B) ρ F R) (hR : 0 ≤ R)
    (hc : ∀ i, Carrier (value (Y:=Y) (b:=b) f) (price σ) σ (u i))
    (hA : 0 < A) (hB : A < B) (ht : ∀ i t, Interior A δ z v (u i t))
    (hx : 0 ≤ x) :
    ∃ g : D → ℂ, Limited Y f b x (overhead (univ : Finset ι) K * R) g ∧
      ∀ t, Admissible K m δ z v (fun i => u i t) →
        ‖F (fun i => z+(u i t:ℂ)*v) - g t‖ ≤
          (overhead (univ : Finset ι) K * R + 1) * Real.exp (-(σ * x^order)) := by
  obtain ⟨g,hg,he⟩ := hf.transport hr (law hr.weak.le f) hR hc hA hB ht
  obtain ⟨g',hg',he'⟩ := hg.truncate hr.weak.le hx
  exact ⟨g',hg',fun t ha => by rw [← he t ha];exact he' t⟩

end Hubbard.Trig

module

public import Hubbard.FluxRestore

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}

theorem same_point (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hw : ∀ z ∈ S, |w z| ≤ δ) :
    Current S w id False δ := by
  refine ⟨hδ,fun z hz => (hw z hz).trans hδ',fun _ h m => False.elim (m h),?_⟩
  intro a b _
  rw [pairing,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
  rw [abs_mul,add_comm]
  exact mul_le_mul (hw z hz) (abs_sub _ _) (abs_nonneg _) hδ

theorem move (hδ : 0 ≤ δ) (hw : ∀ z ∈ S, |w z| ≤ 1) (ht : ∀ z ∈ S, τ z ∉ S → w z = 0)
    (hu : U ⊆ S) (hv : V ⊆ S)
    (h : ∀ f : X → ℝ, pairing S w τ f f = δ * ((∑ z ∈ V, f z) - ∑ z ∈ U, f z)) :
    Current S w τ True δ := by
  refine ⟨hδ,hw,ht,?_⟩
  intro a b he
  rw [he trivial,h,abs_mul,abs_of_nonneg hδ,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hδ
  apply (abs_sub _ _).trans
  have h₀ (T : Finset X) (ht : T ⊆ S) :
      |∑ z ∈ T, b z| ≤ ∑ z ∈ S, |b z| :=
    (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => abs_nonneg _))
  exact add_le_add (h₀ V hv) (h₀ U hu)

theorem Current.neg (h : Current S w τ locked δ) :
    Current S (-w) τ locked δ := by
  have hn (a b) : pairing S (-w) τ a b = -pairing S w τ a b := by
    simp [pairing]
  refine ⟨h.pos,fun z hz => by simpa using h.unit z hz,fun z hz h' => ?_,?_⟩
  · simp [h.support z hz h']
  intro a b he
  rw [hn,abs_neg]
  exact h.weak a b he

def transport (U : ℕ → Finset X) (d : ℕ) (δ : ℝ) (z : X) :=
  δ * ∑ k ∈ range d, if z ∈ U k then (1:ℝ) else 0

theorem transport_bound (U : ℕ → Finset X) (d : ℕ) (hδ : 0 ≤ δ)
    (h : δ*d ≤ 1) (z : X) : |transport U d δ z| ≤ 1 := by
  unfold transport
  rw [abs_mul,abs_of_nonneg hδ,abs_of_nonneg (by positivity : 0 ≤ ∑ k ∈ range d,
    if z ∈ U k then (1:ℝ) else 0)]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hδ
  simpa using (sum_le_sum (s:=range d) (g:=fun _ => (1:ℝ)) (f:=fun k =>
    if z ∈ U k then (1:ℝ) else 0) fun i _ => by split <;> norm_num)

theorem transport_flux {d : ℕ} {U : ℕ → Finset X} (h : ∀ i ≤ d, U i ⊆ S)
    (ha : ∀ i < d, Set.InjOn τ (U i)) (hb : ∀ i < d, (U i).image τ = U (i+1)) (f : X → ℝ) :
    pairing S (transport U d δ) τ f f = δ * ((∑ z ∈ U d, f z) - ∑ z ∈ U 0, f z) := by
  simp only [pairing,transport,mul_assoc,← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm,← sum_range_sub (fun i => ∑ z ∈ U i, f z) d]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← hb i hi,sum_image (ha i hi),← sum_sub_distrib]
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h i hi.le)]

theorem moving_current {d : ℕ} {U : ℕ → Finset X} (h : ∀ i ≤ d, U i ⊆ S)
    (ha : ∀ i < d, Set.InjOn τ (U i)) (hb : ∀ i < d, (U i).image τ = U (i+1))
    (hδ : 0 ≤ δ) (hd : δ*d ≤ 1) : Current S (transport U d δ) τ True δ := by
  apply move hδ (fun z _ => transport_bound _ _ hδ hd z) _ (h 0 (by omega)) (h d le_rfl)
    (transport_flux h ha hb)
  intro z _ hz
  have he (i : ℕ) (hi : i < d) : z ∉ U i := by
    intro hm
    apply hz
    apply h (i+1) hi
    rw [← hb i hi]
    exact mem_image_of_mem _ hm
  rw [transport,sum_eq_zero (fun i hi => ite_eq_right (he i (mem_range.mp hi))),mul_zero]

end Hubbard.Flux

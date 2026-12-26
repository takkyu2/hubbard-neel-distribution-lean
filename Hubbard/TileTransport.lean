module

public import Hubbard.SquareShield

@[expose] public section
noncomputable section
open Classical Filter Topology XY
namespace Hubbard
open Electron Electron.Exchange
namespace LocalTurn
namespace Patch
variable {L R T : ℕ} (he : Even (L+3))
local notation "Y" => Site L
local notation "Γ" => squareBox he
variable {x y z : Site L}

variable {L' : ℕ} {he' : Even (L'+3)} {x' : Site L'}
  {X : Type} [Fintype X] {I A : Finset (Site L)} {J : Finset (Site L')}
  {s : X → ℝ} {D : X → X → Bool → Prop} {f : X ↪ Site L} {g : X ↪ Site L'}
  {h : Site L → ℝ} {u : Site L' → ℝ} {c m : ℝ}
variable {he}

def pull (f : X ↪ Site L) (g : X ↪ Site L') (u : Site L' → ℝ) :=
  Function.extend f (u ∘ g) (fun _ => 0)

omit [Fintype X] in
theorem pull_on (f : X ↪ Site L) (g : X ↪ Site L') (u : Site L' → ℝ) (p : X) :
    pull f g u (f p) = u (g p) := f.injective.extend_apply _ _ _

theorem pull_off (tf : Chart he I f s D) (g : X ↪ Site L') (u : Site L' → ℝ)
    {i : Y} (hi : i ∉ I) : pull f g u i = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨p,rfl⟩; exact hi (tf.mem _))

theorem get_node (tf : Chart he I f s D) {i : Y} (hi : i ∈ I) : ∃ p, f p = i := by
  rw [tf.full] at hi
  obtain ⟨p,_,e⟩ := Finset.mem_map.mp hi
  exact ⟨p,e⟩

theorem pair_sum (tf : Chart he I f s D) (tg : Chart he' J g s D)
    (hz : ∀ i, i ∉ I → h i = 0) (u : Site L' → ℝ) :
    ∑ i, h i * pull f g u i = ∑ j, pull g f h j * u j := by
  have hx (i : Y) (_ : i ∈ Finset.univ) (hi : i ∉ I) :
      h i * pull f g u i = 0 := by rw [hz i hi,zero_mul]
  have hy (j : Site L') (_ : j ∈ Finset.univ) (hj : j ∉ J) :
      pull g f h j * u j = 0 := by rw [pull_off tg _ _ hj,zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ I) hx,
    ← Finset.sum_subset (Finset.subset_univ J) hy,tf.full,tg.full,Finset.sum_map,Finset.sum_map]
  simp only [pull_on]

theorem pull_strain (tf : Chart he I f s D) (tg : Chart he' J g s D)
    (ha : A ⊆ I) (hb : ∀ i ∈ A, ∀ b, (squareBox he).next i b ∈ I)
    (u : Site L' → ℝ) :
    ∑ i ∈ A, Tile.strain he (pull f g u) i ≤ Transverse.dirichlet (squareBox he') u := by
  have hw : I.filter (· ∈ A) = A := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr ha]
  have heq (p : X) (hi : f p ∈ A) :
      Tile.strain he (pull f g u) (f p) = Tile.strain he' u (g p) := by
    apply Finset.sum_congr rfl
    intro b _
    obtain ⟨q,hq⟩ := get_node tf (hb _ hi b)
    have ht := (tg.edge p q b).mp ((tf.edge p q b).mpr hq)
    rw [← hq,← ht,pull_on,pull_on]
  rw [Tile.total_strain]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun j _ _ => Tile.strain_nn he' u j))
  rw [← hw,Finset.sum_filter,tf.full,tg.full,Finset.sum_map,
    Finset.sum_map]
  refine Finset.sum_le_sum fun p _ => ?_
  split
  next hi => exact (heq p hi).le
  exact Tile.strain_nn he' u _

theorem transport (tf : Chart he I f s D) (tg : Chart he' J g s D)
    (ha : A ⊆ I) (hb : ∀ i ∈ A, ∀ b, (squareBox he).next i b ∈ I)
    (hc : Tile.Charged he A h c) :
    Budget he' (pull g f h) c := by
  intro z
  have hz (i : Y) (hi : i ∉ I) : h i = 0 := hc.1 i fun h' => hi (ha h')
  rw [← pair_sum tf tg hz z]
  exact (hc.2 _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pull_strain tf tg ha hb z) (by norm_num)))

theorem pull_bound (tg : Chart he' J g s D) (f : X ↪ Site L) (hm : 0 ≤ m)
    (hu : ∀ i, |h i| ≤ m) (j : Site L') : |pull g f h j| ≤ m := by
  by_cases hj : j ∈ J
  · obtain ⟨p,rfl⟩ := get_node tg hj
    rw [pull_on]
    exact hu _
  rw [pull_off tg _ _ hj,abs_zero]
  exact hm

theorem smaller (hL : Wide L R) (x : Y) {p : Region R} (ht : T ≤ R)
    (hp : place x hL p ∈ Halo.box x T) : p.val ∈ Halo.offsets T := by
  obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hp
  have hq' : q ∈ Halo.offsets (R+1) := by
    simp only [Halo.offsets,Finset.mem_product,Finset.mem_Icc] at hq ⊢
    omega
  have hh : q = p.val := inject hL hq' (offset_mem p) (add_left_cancel heq)
  exact hh ▸ hq

theorem pull_zero {hL : Wide L R} {hL' : Wide L' R} (ht : T ≤ R)
    (hz : ∀ i, i ∉ Halo.box x T → h i = 0)
    (j : Site L') (hj : j ∉ Halo.box x' T) :
    pull (place x' hL') (place x hL) h j = 0 := by
  by_cases hi : ∃ p, place x' hL' p = j
  · obtain ⟨p,rfl⟩ := hi
    rw [pull_on]
    exact hz _ (fun hx => hj (Finset.mem_image.mpr ⟨p.val,smaller hL x ht hx,rfl⟩))
  exact Function.extend_apply' _ _ _ hi

theorem source_le (hm : 0 ≤ m) (hu : ∀ i, |h i| ≤ m) (i : Y) :
    |staggerField h i| ≤ m := by
  rw [staggerField,abs_div,abs_mul,Torus.sign_abs,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hm,hu i]

theorem load_sum {w : Y → ℝ} (hm : 0 ≤ m) (hu : ∀ i, |h i| ≤ m)
    (hw : ∀ i, |w i| ≤ m) (hc : ∀ i, i ∉ Halo.box x T → h i = 0)
    (hz : ∀ i ∈ Halo.box x (2*T+1), w i = 0) (i : Y) :
    |(w + staggerField h) i| ≤ m := by
  by_cases hi : i ∈ Halo.box x T
  · rw [Pi.add_apply,hz i (Halo.mono hi (by omega)),zero_add]
    exact source_le hm hu i
  simpa [staggerField,hc i hi] using hw i

end Patch
end LocalTurn
end Hubbard

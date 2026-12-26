module

public import Hubbard.SinglePatch

@[expose] public section
noncomputable section
open Classical Filter Topology XY Finset
namespace Hubbard
open Electron Transverse
namespace LocalTurn
namespace Patch
variable {ι : Type} {F : Finset ι} {L T : ℕ} {x : ι → Site L} {i j : ι}
local notation "Y" => Site L

def Packed (F : Finset ι) (x : ι → Y) (T : ℕ) :=
  ∃ U : ι → Finset Y, (F : Set ι).PairwiseDisjoint U ∧
    ∀ i ∈ F, (U i).card = T^2 ∧ U i ⊆ Halo.box (x i) T

def Spaced (F : Finset ι) (x : ι → Y) (T : ℕ) :=
  (F : Set ι).Pairwise (fun i j => x j ∉ Halo.box (x i) (3*T+1))

def closeTo (F : Finset ι) (x : ι → Y) (T : ℕ) (i : ι) :=
  F.filter fun j => x j ∈ Halo.box (x i) (3*T+1)

theorem Packed.mono {J : Finset ι} (hp : Packed F x T) (h : J ⊆ F) : Packed J x T := by
  obtain ⟨U,hd,hu⟩ := hp
  exact ⟨U,fun _ hi _ hj hne => hd (h hi) (h hj) hne,fun i hi => hu i (h hi)⟩

theorem Packed.degree (hp : Packed F x T) (ht : 0 < T) (i : ι) :
    (closeTo F x T i).card ≤ 121 := by
  obtain ⟨U,hd,hu⟩ := hp
  let J := closeTo F x T i
  have hj : J ⊆ F := filter_subset _ _
  have hs : J.biUnion U ⊆ Halo.box (x i) (4*T+1) := by
    intro y hy
    obtain ⟨j,hj',hy⟩ := mem_biUnion.mp hy
    exact Halo.mono (Halo.triangle (mem_filter.mp hj').2 ((hu j (hj hj')).2 hy)) (by omega)
  have hc : (J.biUnion U).card = J.card * T^2 := by
    rw [card_biUnion (s:=J) (t:=U) (fun _ h₁ _ h₂ hn => hd (hj h₁) (hj h₂) hn)]
    exact (sum_congr rfl (fun j h => (hu j (hj h)).1)).trans (by simp)
  have hb := (card_le_card hs).trans (Halo.card _ _)
  rw [hc] at hb
  have h : (2*(4*T+1)+1)^2 ≤ 121*T^2 :=
    (Nat.pow_le_pow_left (by omega : 2*(4*T+1)+1 ≤ 11*T) 2).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_right (hb.trans h) (by positivity)

theorem Packed.paint (hp : Packed F x T) (ht : 0 < T) :
    ∃ g : ι → Fin 122, ∀ i ∈ F, ∀ j ∈ F, i ≠ j → g i = g j → x j ∉ Halo.box (x i) (3*T+1) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert a F ha ih =>
    have hf := hp.mono (subset_insert a F)
    obtain ⟨g,hg⟩ := ih hf
    have hb : ((closeTo F x T a).image g).card < (univ : Finset (Fin 122)).card := by
      have hh := card_image_le (s:=closeTo F x T a) (f:=g)
      rw [card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt (hh.trans (hf.degree ht a)) (by decide)
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card hb
    let f := Function.update g a b
    have hev (i : ι) (hi : i ∈ F) : f i = g i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    have hnew (i : ι) (hi : i ∈ F) (hh : f a = f i) :
        x i ∉ Halo.box (x a) (3*T+1) := by
      intro hx
      rw [hev i hi,show f a = b by simp [f]] at hh
      exact hb (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,hh.symm⟩)
    refine ⟨f,?_⟩
    intro i hi j hj hne he
    rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
    · exact (hne rfl).elim
    · exact hnew j hj' he
    · exact fun h => hnew i hi' he.symm (Halo.symm h)
    rw [hev i hi',hev j hj'] at he
    exact hg i hi' j hj' hne he

theorem Packed.score (hp : Packed F x T) (ht : 0 < T) {a : ι → ℝ} {B : ℝ}
    (h : ∀ J ⊆ F, Spaced J x T → ∑ i ∈ J, a i ≤ B) :
    ∑ i ∈ F, a i ≤ 122 * B := by
  obtain ⟨g,hg⟩ := hp.paint ht
  rw [← sum_fiberwise F g a]
  have hb (j : Fin 122) :
      ∑ i ∈ F with g i = j, a i ≤ B := by
    refine h _ (filter_subset _ _) ?_
    intro i hi k hk hne
    exact hg i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 hne
      ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
  exact (sum_le_sum (fun j _ => hb j)).trans_eq (by simp)

theorem corner (y : Y) (T : ℕ) : Tile.points y T ⊆ Halo.box y T := by
  intro z hz
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hz
  simp only [mem_product,mem_range] at hp
  exact Halo.mem.mpr ⟨(i,j),by dsimp; omega,by dsimp; omega,by simp [Tile.node,project]⟩

theorem of_points (ht : T ≤ L+3)
    (hd : (F : Set ι).PairwiseDisjoint fun i => Tile.points (x i) T) :
    Packed F x T :=
  ⟨_,hd,fun _ _ => ⟨Tile.nodes_card _ ht,corner _ _⟩⟩

variable {he : Even (L+3)} {h : ι → Site L → ℝ} {c : ι → ℝ} {m r : ℝ}
local notation "Γ" => squareBox he

theorem Spaced.clear (hs : Spaced (insert i F) x T) (hi : i ∉ F)
    (hc : ∀ j ∈ F, Tile.Charged he (Halo.box (x j) T) (h j) (c j)) :
    ∀ y ∈ Halo.box (x i) (2*T+1), (∑ j ∈ F, staggerField (h j)) y = 0 := by
  intro y hy
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  have hn : y ∉ Halo.box (x j) T := by
    intro h'
    apply hs (mem_insert_self i F) (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm
    exact Halo.mono (Halo.triangle hy (Halo.symm h')) (by omega)
  simp [staggerField,(hc j hj).1 y hn]

theorem Spaced.change (ht : 0 < T) (hL : Wide L (2*T))
    (hm : 0 ≤ m) (hr : 0 < r) (hs : Spaced F x T)
    (hu : ∀ i ∈ F, ∀ y, |h i y| ≤ m)
    (hc : ∀ i ∈ F, Tile.Charged he (Halo.box (x i) T) (h i) (c i)) :
    (∀ y, |(∑ i ∈ F, staggerField (h i)) y| ≤ m) ∧
    Transverse.variation Γ r 1 (scaled r (∑ i ∈ F, staggerField (h i))) 0 0 ≤
      r^2 * ∑ i ∈ F, (c i + overhead T m r) := by
  induction F using Finset.induction_on with
  | empty =>
    have hz : scaled (M:=Y) r 0 = 0 := by ext; simp [scaled]
    simp [hz,Transverse.variation,hm]
  | @insert a F ha ih =>
    have hs' : Spaced F x T :=
      fun _ h₁ _ h₂ => hs (mem_insert_of_mem h₁) (mem_insert_of_mem h₂)
    have hc' := fun j (hj : j ∈ F) => hc j (mem_insert_of_mem hj)
    obtain ⟨hw,hp⟩ := ih hs' (fun j hj => hu j (mem_insert_of_mem hj)) hc'
    have hz := hs.clear ha hc'
    have h₁ := hu a (mem_insert_self a F)
    have h₂ := hc a (mem_insert_self a F)
    rw [sum_insert ha,sum_insert ha,add_comm (staggerField _)]
    refine ⟨load_sum hm h₁ hw h₂.1 hz,?_⟩
    have h₃ := single_change ht hL hm hr h₁ hw h₂ hz
    unfold Transverse.variation at hp h₃ ⊢
    linarith only [hp,h₃]

end Patch
end LocalTurn
end Hubbard

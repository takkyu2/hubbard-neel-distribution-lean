module

public import Hubbard.ChildIncrement

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}
variable {n e S : ℕ} {l : κ → Site L}
open Tile

abbrev Index := ℕ × ℕ

def grid (n : ℕ) : Finset Index := range n ×ˢ range n

theorem in_grid {v : Index} : v ∈ grid n ↔ v.1 < n ∧ v.2 < n := by
  simp [grid]

theorem grid_size (n : ℕ) : (grid n).card = n^2 := by simp [grid,sq]

def walk (x : Y) (p : Index) := node x p.1 p.2

theorem walk_walk (x : Y) (p q : Index) : walk (walk x p) q = walk x (p+q) := by
  simp [walk,node,add_assoc,Prod.mk_add_mk]

theorem in_square {x y : Y} :
    y ∈ points x n ↔ ∃ p ∈ grid n, walk x p = y := mem_image

theorem walk_shift (z : Y) (p : Index) (h : p.1 + j ≤ n ∧ p.2 + j ≤ n) :
    points (walk z p) j ⊆ points z n := by
  intro y hy
  obtain ⟨q,hq,rfl⟩ := in_square.mp hy
  rw [in_grid] at hq
  exact in_square.mpr ⟨p+q,in_grid.mpr (by simp only [Prod.fst_add,Prod.snd_add];omega),
    (walk_walk _ _ _).symm⟩

theorem points_mono (x : Y) (h : j ≤ n) : points x j ⊆ points x n := by
  intro y hy
  obtain ⟨q,hq,rfl⟩ := in_square.mp hy
  rw [in_grid] at hq
  exact in_square.mpr ⟨q,in_grid.mpr (by omega),rfl⟩

def digit (e : ℕ) (q p : Index) : Index := (q.1*e+p.1,q.2*e+p.2)

theorem digit_inside {q p : Index} (hq : q ∈ grid n) (hp : p ∈ grid e) :
    digit e q p ∈ grid (n*e) := by
  have h {i l : ℕ} (hi : i < n) (hl : l < e) : i*e+l < n*e :=
    (Nat.add_lt_add_left hl (i*e)).trans_le (by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right e (show i+1 ≤ n from hi))
  rw [in_grid] at hq hp
  exact in_grid.mpr ⟨h hq.1 hp.1,h hq.2 hp.2⟩

theorem digit_unique {q p q' p' : Index} (hp : p ∈ grid e) (hp' : p' ∈ grid e)
    (h : digit e q p = digit e q' p') : q = q' ∧ p = p' := by
  have h₀ {i k l m : ℕ} (hi : i < k) (hl : l < e) : i*e+l < k*e+m := by
    have h₁ := Nat.mul_le_mul_right e (show i+1 ≤ k from hi)
    rw [Nat.succ_mul] at h₁
    omega
  have h₁ {i k l m : ℕ} (hl : l < e) (hm : m < e) (hh : i*e+l = k*e+m) : i = k ∧ l = m := by
    rcases lt_trichotomy i k with h|rfl|h
    · exact False.elim ((h₀ (m:=m) h hl).ne hh)
    · exact ⟨rfl,Nat.add_left_cancel hh⟩
    exact False.elim ((h₀ (m:=l) h hm).ne hh.symm)
  rw [in_grid] at hp hp'
  have hx := h₁ hp.1 hp'.1 (congrArg Prod.fst h)
  have hy := h₁ hp.2 hp'.2 (congrArg Prod.snd h)
  exact ⟨Prod.ext hx.1 hy.1,Prod.ext hx.2 hy.2⟩

theorem grid_split (n e : ℕ) (f : Index → ℝ) :
    ∑ v ∈ grid (n*e), f v = ∑ p ∈ grid e, ∑ q ∈ grid n, f (digit e q p) := by
  let v := fun p : Index × Index => digit e p.2 p.1
  have hv : Set.InjOn v ((grid e ×ˢ grid n : Finset _) : Set _) := by
    intro p hp q hq h
    obtain ⟨h₁,h₂⟩ := digit_unique (mem_product.mp hp).1 (mem_product.mp hq).1 h
    exact Prod.ext h₂ h₁
  have he : (grid e ×ˢ grid n).image v = grid (n*e) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact digit_inside (mem_product.mp hp).2 (mem_product.mp hp).1
    rw [card_image_of_injOn hv,card_product,grid_size,grid_size,grid_size,mul_pow,mul_comm]
  rw [← he,sum_image hv,sum_product]

theorem digit_translate (e : ℕ) (q p r : Index) :
    digit e q p + r = digit e q r + p := by
  ext <;> simp [digit] <;> omega

theorem grid_add {p q : Index} (hp : p ∈ grid n) (hq : q ∈ grid n) :
    p+q ∈ grid (2*n) := by
  rw [in_grid] at *
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem grid_mono {p : Index} (h : e ≤ n) (hp : p ∈ grid e) : p ∈ grid n :=
  in_grid.mpr ⟨(in_grid.mp hp).1.trans_le h,(in_grid.mp hp).2.trans_le h⟩

theorem digit_cover {q p : Index} (hq : q ∈ grid n) (hp : p ∈ grid e) (x : Y) :
    points (walk x (digit e q p)) e ⊆ points x (2*(n*e)) := by
  intro y hy
  obtain ⟨r,hr,rfl⟩ := in_square.mp hy
  have he : e ≤ n*e := Nat.le_mul_of_pos_left e ((Nat.zero_le _).trans_lt (in_grid.mp hq).1)
  exact in_square.mpr ⟨_,grid_add (digit_inside hq hp) (grid_mono he hr),(walk_walk ..).symm⟩

theorem digit_disjoint (x : Y) (hL : 2*(n*e) ≤ L+3) {p : Index} (hp : p ∈ grid e) :
    (grid n : Set Index).PairwiseDisjoint fun q => points (walk x (digit e q p)) e := by
  intro q hq v hv hne
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  obtain ⟨r,hr,rfl⟩ := in_square.mp hy
  obtain ⟨r',hr',he⟩ := in_square.mp hy'
  have hn : e ≤ n*e := Nat.le_mul_of_pos_left e ((Nat.zero_le _).trans_lt (in_grid.mp hq).1)
  rw [walk_walk,walk_walk] at he
  have h₀ := nodes_inj x hL (grid_add (digit_inside hv hp) (grid_mono hn hr'))
    (grid_add (digit_inside hq hp) (grid_mono hn hr)) he
  rw [digit_translate e v p r',digit_translate e q p r] at h₀
  exact hne (digit_unique hr hr' (add_right_cancel h₀.symm)).1

def starts (z : κ → Y) (e : ℕ) (p : Index) (q : κ × Index) :=
  walk (z q.1) (digit e q.2 p)

theorem Blocks.partition (h : Blocks F T x U z (n*(2*j))) (hj : 1 ≤ j) (hL : T ≤ L+3)
    {p : Index} (hp : p ∈ grid (2*j)) :
    Blocks F T x (U ×ˢ grid n) (starts z (2*j) p) j := by
  have h₀ := h.small
  have hn : 0 < n := Nat.pos_of_mul_pos_right h.side
  refine ⟨h.outer,?_,?_,hj,le_trans (Nat.le_mul_of_pos_left _ hn) (by omega)⟩
  · rintro ⟨k,q⟩ hk ⟨l,v⟩ hl hne
    obtain ⟨hk,hq⟩ := mem_product.mp hk
    obtain ⟨hl,hv⟩ := mem_product.mp hl
    by_cases he : k = l
    · subst l
      exact digit_disjoint (z k) (h₀.trans hL) hp hq hv (fun he => hne (Prod.ext rfl he))
    exact (h.split hk hl he).mono (digit_cover hq hp _) (digit_cover hv hp _)
  rintro ⟨k,q⟩ hk
  obtain ⟨hk,hq⟩ := mem_product.mp hk
  obtain ⟨i,hi,hh⟩ := h.home k hk
  exact ⟨i,hi,(digit_cover hq hp _).trans hh⟩

end Signal
end Hubbard

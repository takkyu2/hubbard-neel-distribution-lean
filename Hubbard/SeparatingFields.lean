module

public import Hubbard.PatchAxis

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding energy
open scoped Matrix ComplexConjugate
namespace Hubbard
open Fermion Electron Transverse
namespace LocalTurn
namespace Patch
variable {ι : Type} {F : Finset ι} {L T : ℕ} {x : ι → Site L} {i j : ι}
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {he : Even (L+3)} {h : ι → Site L → ℝ} {c : ι → ℝ} {m r : ℝ}
  {ψ φ : Ket (Site L)}
local notation "Γ" => squareBox he
variable {a : ℝ × ℝ × ℝ} {u t : ℝ}
variable {κ : Type} {I : ι → Finset κ} {y : ι → κ → Site L} {s : ι → κ → ℕ}
  {v : Site L → ℝ}

def restrictTo (A : Finset Y) (v : Y → ℝ) (z : Y) := if z ∈ A then v z else 0

theorem restricted_value (φ : Ket Y) (a : ℝ × ℝ × ℝ) (A : ι → Finset Y)
    (hd : (F : Set ι).PairwiseDisjoint A)
    (hz : ∀ z, z ∉ F.biUnion A → v z = 0) :
    ∑ i ∈ F, momentField φ a (restrictTo (A i) v) = momentField φ a v := by
  let f (i : Y) := v i * Torus.sign i * (ev φ (Mixed.localSpin ω i a)).re
  calc
    _ = ∑ i ∈ F, ∑ z ∈ A i, f z := by
      refine sum_congr rfl fun i _ => ?_
      simp [momentField,restrictTo,ite_mul,f]
    _ = ∑ z ∈ F.biUnion A, f z := (sum_biUnion hd).symm
    _ = _ := sum_subset (subset_univ _) (fun z _ h => by simp [f,hz z h])

def pieces (I : ι → Finset κ) (y : ι → κ → Y) (s : ι → κ → ℕ) (i : ι) :=
  (I i).biUnion fun j => Tile.points (y i j) (s i j)

def charge (I : ι → Finset κ) (y : ι → κ → Y) (s : ι → κ → ℕ) (v : Y → ℝ) (i : ι) :=
  ∑ j ∈ I i, (s i j:ℝ)^2 * ∑ z ∈ Tile.points (y i j) (s i j), v z ^ 2

theorem piece_charge (he : Even (L+3)) (i : ι)
    (hn : ∀ j ∈ I i, 0 < s i j) (hs : ∀ j ∈ I i, s i j ≤ L+3)
    (hd : (I i : Set κ).PairwiseDisjoint fun j => Tile.points (y i j) (s i j))
    (hi : pieces I y s i ⊆ Tile.points (x i) T)
    (hz : ∀ j ∈ I i, ∑ z ∈ Tile.points (y i j) (s i j), v z = 0) :
    Tile.Charged he (Halo.box (x i) T)
      (restrictTo (pieces I y s i) v) (charge I y s v i) := by
  have hh (j : κ) (hj : j ∈ I i) (z : Y) (hz : z ∈ Tile.points (y i j) (s i j)) :
      restrictTo (pieces I y s i) v z = v z :=
    ite_eq_left (mem_biUnion.mpr ⟨j,hj,hz⟩)
  have hc := Tile.packed he hn hs hd (hi.trans (corner _ _))
    (h:=restrictTo (pieces I y s i) v) (fun z h => ite_eq_right h)
    (fun j hj => (sum_congr rfl (hh j hj)).trans (hz j hj))
  have hx : (∑ j ∈ I i, (s i j:ℝ)^2 * ∑ z ∈ Tile.points (y i j) (s i j),
      restrictTo (pieces I y s i) v z ^ 2) = charge I y s v i := by
    refine sum_congr rfl fun j hj => congrArg _ (sum_congr rfl ?_)
    exact fun z hz => by rw [hh j hj z hz]
  rwa [hx] at hc

structure Tiling (F : Finset ι) (T : ℕ) (x : ι → Y)
    (I : ι → Finset κ) (y : ι → κ → Y) (s : ι → κ → ℕ) : Prop where
  split : (F : Set ι).PairwiseDisjoint fun i => Tile.points (x i) T
  pos : ∀ i ∈ F, ∀ j ∈ I i, 0 < s i j
  small : ∀ i ∈ F, ∀ j ∈ I i, s i j ≤ T
  inner : ∀ i ∈ F, (I i : Set κ).PairwiseDisjoint fun j => Tile.points (y i j) (s i j)
  contained : ∀ i ∈ F, pieces I y s i ⊆ Tile.points (x i) T

theorem Tiling.disjoint (p : Tiling F T x I y s) :
    (F : Set ι).PairwiseDisjoint (pieces I y s) :=
  p.split.mono_on (fun i hi => p.contained i hi)

/-- The separating-field bound, in the physical units of MS (18.2). -/
theorem separating {B : ℕ} (ht : 4 ≤ T) (hb : T ≤ B) (hL : 12*B ≤ L+3)
    (p : Tiling F T x I y s) (hm : 0 ≤ m) (hv : ∀ z, |v z| ≤ m)
    (ho : ∀ z, z ∉ F.biUnion (pieces I y s) → v z = 0)
    (hz : ∀ i ∈ F, ∀ j ∈ I i, ∑ z ∈ Tile.points (y i j) (s i j), v z = 0)
    (ht' : 0 < t) (hu : 0 < u)
    (hg : Ground Γ ω t u ψ) (hn : mass φ = 1) (hf : Half ω φ) (ha : Direction a) :
    t^2/u * (momentField φ a v - 122 * (∑ i ∈ F, charge I y s v i) -
      F.card * (principal m * (Real.log T)^2 + reserve B m * (t/u))) ≤
      energy Γ ω t u φ - energy Γ ω t u ψ := by
  have htL : T ≤ L+3 := by omega
  have hp := of_points htL p.split
  have hw : ∀ i ∈ F, ∀ z, |restrictTo (pieces I y s i) v z| ≤ m := by
    intro i _ z
    unfold restrictTo
    split
    · exact hv z
    simpa using hm
  have hc := fun i hi => piece_charge he i (p.pos i hi)
    (fun j hj => (p.small i hi j hj).trans htL) (p.inner i hi) (p.contained i hi) (hz i hi)
  have huv := hp.physical (by omega) (by unfold Wide; omega) hm ht' hu hw hc hg hn hf ha
  rw [restricted_value φ a _ p.disjoint ho] at huv
  refine le_trans ?_ huv
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (fee_le ht hb hm (div_pos ht' hu).le) (by positivity)) _)
    (by positivity)

end Patch
end LocalTurn
end Hubbard

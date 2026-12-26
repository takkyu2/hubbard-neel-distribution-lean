module

public import Hubbard.TwoWindows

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
variable {μ : Measure (Space (Site L))} [IsProbabilityMeasure μ]
  {i k : ℕ}
variable {N : ℕ} {hN : N+3 ≤ L+3} {r : Space (Site L)}
open Seed
variable {v w η : ℝ}

theorem garden_inside {x y : Y} (hy : y ∈ garden x N) :
    y + ((1:Coord L),1) ∈ points x (2*(N+3)) := by
  obtain ⟨w,hw,hy⟩ := mem_biUnion.mp hy
  obtain ⟨v,hv,rfl⟩ := in_square.mp hw
  obtain ⟨a,hu,hv',rfl⟩ := Halo.mem.mp hy
  let q : Index := ((a.1+1).toNat,(a.2+1).toNat)
  have h : project L a + ((1:Coord L),1) = ((q.1:Coord L),(q.2:Coord L)) := by
    have h₁ : ((a.1+1).toNat:Coord L) = (a.1:Coord L)+1 := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,Int.cast_one]
    have h₂ : ((a.2+1).toNat:Coord L) = (a.2:Coord L)+1 := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_add,Int.cast_one]
    simp [q,project,Prod.mk_add_mk,h₁,h₂]
  rw [add_assoc,h]
  refine in_square.mpr ⟨v+q,?_,(walk_walk x v q).symm⟩
  rw [in_grid] at hv ⊢
  simp only [Prod.fst_add,Prod.snd_add,q]
  omega

theorem Blocks.gardens (h : Blocks F T x U z (N+3)) :
    (U : Set κ).PairwiseDisjoint fun q => garden (z q) N := by
  intro q hq q' hq' hn
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.disjoint_left.mp (h.split hq hq' hn) (garden_inside hi) (garden_inside hj)

theorem coord_gap (h : ∀ i : Fin 3, Increments T μ (coord i)) (hL : T ≤ L+3)
    (hU : Blocks F T x U z (2^n)) (hi : i ≤ n)
    (hs : 480000000 ≤ (↑(2^i:ℕ):ℝ)*tolerance i^2)
    (hb : cutoff * F.card * (Real.log T)^2 ≤ U.card*tolerance n^2) :
    μ.real {r | weight U (2^n) * (300*tolerance i) <
      totalVar (2^n) (2^i) U z r} ≤ 3*risk U n := by
  let A := fun l : Fin 3 => {r | weight U (2^n) * (100*tolerance i) <
    totalGap (2^n) (2^i) U z (spin r l)}
  suffices {r | weight U (2^n) * (300*tolerance i) <
      totalVar (2^n) (2^i) U z r} ⊆ ⋃ l, A l by
    refine (measureReal_mono this (measure_ne_top μ _)).trans
      ((measureReal_iUnion_fintype_le A).trans ?_)
    refine (sum_le_card_nsmul _ _ _ fun l _ => Increments.dyadic (@h l) hL hU hi hs hb).trans_eq ?_
    norm_num [nsmul_eq_mul]
  intro r hr
  simp only [Set.mem_ofPred_eq,totalVar_eq] at hr
  by_contra he
  have hh (l : Fin 3) : totalGap (2^n) (2^i) U z (spin r l) ≤
      weight U (2^n) * (100*tolerance i) :=
    le_of_not_gt fun h => he (Set.mem_iUnion.mpr ⟨l,h⟩)
  apply not_lt_of_ge _ hr
  refine (sum_le_card_nsmul _ _ _ fun l _ => hh l).trans_eq ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def failures (U : Finset κ) (z : κ → Y) (n k : ℕ) (v η : ℝ) :=
  {r : Space Y | ∀ q ∈ U, ¬ Steady (2^n) (2^k) v η (z q) r}

def overflow (U : Finset κ) (z : κ → Y) (n i : ℕ) :=
  {r : Space Y | weight U (2^n) * (300*tolerance i) < totalVar (2^n) (2^i) U z r}

theorem failed_prob (h : ∀ l : Fin 3, Increments T μ (coord l)) (hL : T ≤ L+3)
    (hU : Blocks F T x U z (2^n)) (hi : i ≤ n) (hk : k ≤ n)
    (hs : 480000000 ≤ (↑(2^i:ℕ):ℝ)*tolerance i^2)
    (hs' : 480000000 ≤ (↑(2^k:ℕ):ℝ)*tolerance k^2)
    (hb : cutoff * F.card * (Real.log T)^2 ≤ U.card*tolerance n^2)
    (hv : 0 ≤ v) (hη : 0 < η) (hS : 2^n = N+3) (hN : N+3 ≤ L+3)
    (hw : v + (9/2)*(2:ℝ)^i/2^n + 7/η * (300*tolerance k) + 3*(300*tolerance i) ≤ w)
    (hf : μ.real {r | countRead (boxF (2^i)) U z hN r ≤ w*(U.card * XY.volume N)} ≤ b) :
    μ.real (failures U z n k v η) ≤ b + 6*risk U n := by
  let A := {r | countRead (boxF (2^i)) U z hN r ≤ w*(U.card * XY.volume N)}
  have he : failures U z n k v η ⊆ A ∪ (overflow U z n i ∪ overflow U z n k) := by
    intro r hr
    apply or_iff_not_imp_right.mpr
    intro hx
    apply failed_bound (σ:=300*tolerance i) (ρ:=300*tolerance k) (e:=2^k) (j:=2^i) hN hS (by positivity) (Nat.pow_le_pow_right (by decide) hi)
      (hU.small.trans hL) hv hη _ hr
      (le_of_not_gt fun h => hx (Or.inl h)) (le_of_not_gt fun h => hx (Or.inr h))
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hw
  rw [show b + 6*risk U n = b + (3*risk U n + 3*risk U n) by ring]
  exact (measureReal_mono he (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hf ((measureReal_union_le _ _).trans
      (add_le_add (coord_gap h hL hU hi hs hb) (coord_gap h hL hU hk hs' hb)))))

end Signal
end Hubbard

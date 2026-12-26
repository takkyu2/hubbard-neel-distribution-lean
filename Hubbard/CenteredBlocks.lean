module

public import Hubbard.BalancedTail

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ} {S : Finset (Site L)}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}

structure Blocks (F : Finset ι) (T : ℕ) (x : ι → Y) (U : Finset κ)
    (z : κ → Y) (j : ℕ) : Prop where
  outer : (F : Set ι).PairwiseDisjoint fun i => Tile.points (x i) T
  split : (U : Set κ).PairwiseDisjoint fun q => Tile.points (z q) (2*j)
  home : ∀ q ∈ U, ∃ i ∈ F, Tile.points (z q) (2*j) ⊆ Tile.points (x i) T
  side : 1 ≤ j
  small : 2*j ≤ T

def group (T : ℕ) (x : ι → Y) (U : Finset κ) (z : κ → Y) (j : ℕ) (i : ι) :=
  U.filter fun q => Tile.points (z q) (2*j) ⊆ Tile.points (x i) T

theorem Blocks.plan (h : Blocks F T x U z j) :
    Tiling F T x (group T x U z j) (fun _ => z) (fun _ _ => 2*j) := by
  refine ⟨h.outer,fun _ _ _ _ => by have := h.side;omega,fun _ _ _ _ => h.small,
    fun _ _ _ hu _ hv hne => h.split (mem_filter.mp hu).1 (mem_filter.mp hv).1 hne,?_⟩
  intro i _ q hq
  obtain ⟨q',hh,hq⟩ := mem_biUnion.mp hq
  exact (mem_filter.mp hh).2 hq

theorem Blocks.union_eq (h : Blocks F T x U z j) :
    tiles F (group T x U z j) (fun _ => z) (fun _ _ => 2*j) =
      U.biUnion fun q => Tile.points (z q) (2*j) := by
  ext y
  simp only [tiles,pieces,group,mem_biUnion,mem_filter]
  constructor
  · rintro ⟨i,_,q,⟨hq,_⟩,hy⟩
    exact ⟨q,hq,hy⟩
  rintro ⟨q,hq,hy⟩
  obtain ⟨i,hi,hs⟩ := h.home q hq
  exact ⟨i,hi,q,⟨hq,hs⟩,hy⟩

theorem Blocks.total (h : Blocks F T x U z j) (f : Y → ℝ) :
    (∑ i ∈ F, ∑ q ∈ group T x U z j i, ∑ w ∈ Tile.points (z q) (2*j), f w) =
      ∑ w ∈ U.biUnion (fun q => Tile.points (z q) (2*j)), f w := by
  rw [← h.union_eq,tiles,sum_biUnion h.plan.disjoint]
  refine sum_congr rfl fun i hi => ?_
  exact (sum_biUnion (h.plan.inner i hi)).symm

theorem Blocks.size (h : Blocks F T x U z j) (hL : T ≤ L+3) :
    ((U.biUnion (fun q => Tile.points (z q) (2*j))).card:ℝ) =
      4 * U.card * (j:ℝ)^2 := by
  rw [card_biUnion h.split]
  simp only [Tile.nodes_card _ (h.small.trans hL),sum_const,nsmul_eq_mul]
  push_cast
  ring

theorem Blocks.balance (h : Blocks F T x U z j) (hL : T ≤ L+3)
    (ha : ∀ w, |g w| ≤ 1/(j:ℝ)^2)
    (ho : ∀ w ∉ U.biUnion (fun q => Tile.points (z q) (2*j)), g w = 0)
    (hz : ∀ q ∈ U, ∑ w ∈ Tile.points (z q) (2*j), g w = 0) :
    Balanced F T x (group T x U z j) (fun _ => z) (fun _ _ => 2*j) g U.card j := by
  refine ⟨h.plan,by exact_mod_cast h.side,by positivity,ha,h.union_eq.symm ▸ ho,
    fun _ _ q hq => hz q (mem_filter.mp hq).1,by rw [h.union_eq,h.size hL],?_⟩
  have hj : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from h.side)
  have hh (w : Y) : g w ^ 2 ≤ (1/(j:ℝ)^2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha w) 2
  unfold toll Patch.charge
  simp only [← mul_sum]
  rw [h.total (fun w => g w ^ 2)]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_card_nsmul _ _ _ fun w _ => hh w) (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul,h.size hL]
  push_cast
  field_simp
  ring

structure Centered (U : Finset κ) (z : κ → Y) (j : ℕ) (H : κ → Y → ℝ) : Prop where
  amp : ∀ q ∈ U, ∀ w, |H q w| ≤ 1/(j:ℝ)^2
  outside : ∀ q ∈ U, ∀ w ∉ Tile.points (z q) (2*j), H q w = 0
  zero : ∀ q ∈ U, ∑ w ∈ Tile.points (z q) (2*j), H q w = 0

def assemble (U : Finset κ) (H : κ → Y → ℝ) (w : Y) := ∑ q ∈ U, H q w

theorem Centered.assemble_eq (hc : Centered U z j H) (h : Blocks F T x U z j)
    {q : κ} (hq : q ∈ U) {w : Y} (hw : w ∈ Tile.points (z q) (2*j)) :
    assemble U H w = H q w := by
  unfold assemble
  exact sum_eq_single_of_mem q hq (fun p hp hn => hc.outside p hp w
    (fun hy => disjoint_left.mp (h.split hp hq hn) hy hw))

theorem Centered.assemble_off (hc : Centered U z j H)
    (w : Y) (hw : w ∉ U.biUnion (fun q => Tile.points (z q) (2*j))) :
    assemble U H w = 0 :=
  sum_eq_zero fun q hq => hc.outside q hq w (fun hx => hw (mem_biUnion.mpr ⟨_,hq,hx⟩))

theorem Centered.balance (hc : Centered U z j H) (h : Blocks F T x U z j) (hL : T ≤ L+3) :
    Balanced F T x (group T x U z j) (fun _ => z) (fun _ _ => 2*j) (assemble U H) U.card j := by
  refine h.balance hL ?_ hc.assemble_off ?_
  · intro w
    by_cases hw : w ∈ U.biUnion (fun q => Tile.points (z q) (2*j))
    · obtain ⟨q,hq,hy⟩ := mem_biUnion.mp hw
      rw [hc.assemble_eq h hq hy]
      exact hc.amp q hq w
    rw [hc.assemble_off w hw,abs_zero]
    positivity
  exact fun q hq => (sum_congr rfl fun _ hw => hc.assemble_eq h hq hw).trans (hc.zero q hq)

theorem sample_assemble (U : Finset κ) (H : κ → Y → ℝ) (a : Mixed.V3) (r : Space Y) :
    sample (assemble U H) a r = ∑ q ∈ U, sample (H q) a r := by
  simp only [sample,projection,assemble,sum_mul]
  rw [sum_comm]

end Signal
end Hubbard

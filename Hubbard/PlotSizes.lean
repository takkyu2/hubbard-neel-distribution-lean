module

public import Hubbard.NormalizedFlux
public import Hubbard.ScoreControls

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal
variable {n L l j k d : ℕ} {z o : Site L} {s t : Signal.Index} {W : Finset (Site L)}
open Weave
variable {p : Plane} {r r' : Space (Site L)} {i : Site L}
variable {c σ : ℝ} {m N : ℕ} {R P E : Finset (Site L)} {α : Probe W n l}
  {x : ℝ} {he : Even (L+3)} {F : W → Space (Site L) → ℝ}
open Fermion
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Finset (Site L)}
    {Z : ι → Finset (Site L)} {D : ι → κ → Finset (Site L)} {π : Config κ}
open Cascade
variable {G : ∀ i, Probe (Q i) n l} {J : ι → Finset κ} {price : κ → ℝ}
  {score : κ → Space (Site L) → ℝ} {F : Label Q → Space (Site L) → ℝ}
  {P E : ι → Finset (Site L)}
variable {μ : Measure (Space (Site L))} {T : Finset κ} {w : κ → ℝ} {d k : ℝ}
  {P E : Space (Site L) → ι → Finset (Site L)}
variable {S : Finset (Site L)} {B₀ : ℕ}
variable {Y : κ → Finset (Site L)} {q : κ → ℝ}

structure Plots (Q : ι → Finset (Site L)) (n l : ℕ) (x k : ℝ)
    (S : Finset (Site L)) (B : ℕ) : Prop where
  parents : k = Fintype.card ι
  width : Real.exp x ≤ 2*(l:ℝ)
  per : ∀ i, Cap x ((Q i).card:ℝ) (2+1/1000000)
  active : ∀ i, perParent Q n i ⊆ S
  degree : Degree univ (perParent Q n) (small x)
  cover : Degree univ Q B
  sites : Bulk x k S.card (2001/1000)
  low : 1 ≤ B
  high : B ≤ n

theorem Plots.mult (h : Plots Q n l x k S B₀) (G : ∀ i, Probe (Q i) n l) :
    Multiplicity (routes G) B₀ := by
  intro y
  apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mp (h.cover y))
  apply card_le_card_of_injOn Sigma.fst
  · intro z hz
    have he : z.2.val = y := (mem_filter.mp hz).2
    let : DecidableEq (Site L) := fun _ _ => Classical.propDecidable _
    rw [Finset.mem_coe,mem_filter]
    refine ⟨mem_univ _,?_⟩
    rw [← he]
    exact z.2.property
  rintro ⟨i,u⟩ hi ⟨j,v⟩ hj hij
  change i = j at hij
  subst j
  have hv : u.val = y := (mem_filter.mp hi).2
  have hw : v.val = y := (mem_filter.mp hj).2
  rw [Subtype.ext (hv.trans hw.symm)]

theorem Plots.initial (h : Plots Q n l x k S B₀) (hx : Huge x) (Z : ι → Finset (Site L)) :
    Bulk x k (labels Q Z).card (2001/1000) := by
  have hc : (labels Q Z).card ≤ ∑ i, (Q i).card := by
    rw [labels,card_sigma]
    refine sum_le_sum fun i _ => ?_
    exact (card_filter_le ..).trans_eq (by simp)
  have ht : ((labels Q Z).card:ℝ) ≤ ∑ i, ((Q i).card:ℝ) := by exact_mod_cast hc
  apply le_trans ht
  have hh := sum_le_card_nsmul univ (fun i => ((Q i).card:ℝ)) (powR x (2001/1000))
    (fun i _ => ((h.per i).relax (b:=2001/1000) hx.nn (by norm_num)).2)
  rwa [card_univ,nsmul_eq_mul,← h.parents] at hh

theorem Plots.sizes (h : Plots Q n l x k S B₀) (hn : Large n) (hx : logSize n x)
    (hs : Scores (squareBox he) x Y q score) (Z : ι → Finset (Site L))
    (hd : ∀ j, q j < powR x (floorExp 0) →
      (∑ i, ((D i j).card:ℝ)) ≤ powR x (1/1000) * q j) :
    Sizes k x (Real.exp (71*tinyδ*x)) (major n) (contact n B₀) (basic x) 1 (small x)
      (labels Q Z) (barriers Q D) q S Y (Cascade.inverse q) := by
  have h₀ := hs.huge.nn
  refine ⟨hx.scalar hn,(hx.major hn).relax h₀ (by norm_num),
    (hx.contact hn h.high).relax h₀ (by norm_num),generated _ _,
    hs.huge.num (by norm_num) (by norm_num),small_ok x,h.initial hs.huge Z,h.sites,
    hs.width,fun j => (hs.fee j).trans (powR_mono h₀ (by norm_num)),?_⟩
  intro j hj
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (label_card Q (fun i => D i j))
  rw [Nat.cast_sum] at ht
  exact ht.trans (hd j hj)

end Hubbard.Flux

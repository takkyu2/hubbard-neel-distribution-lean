module

public import Hubbard.RetainedFlux
public import Hubbard.RemovedLabels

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

abbrev Label (Q : ι → Finset (Site L)) := Σ i, (Q i : Type)

def labels (Q Z : ι → Finset (Site L)) : Finset (Label Q) :=
  univ.sigma fun i => (univ : Finset (Q i)).filter fun z => z.val ∈ Z i

def barriers (Q : ι → Finset (Site L)) (D : ι → κ → Finset (Site L)) (j : κ) :=
  labels Q (fun i => D i j)

theorem mem_labels (z : Label Q) : z ∈ labels Q Z ↔ z.2.val ∈ Z z.1 := by
  simp [labels]

theorem labels_survive [DecidableEq ι] (Q Z : ι → Finset (Site L))
    (D : ι → κ → Finset (Site L)) (π : Config κ) :
    survive (labels Q Z) (barriers Q D) univ π =
      labels Q (fun i => survive (Z i) (D i) univ π) := by
  ext z
  simp only [survive,blocked,barriers,Finset.mem_sdiff,mem_biUnion,mem_labels]

theorem pad_sum (hs : R ⊆ W) (F : W → Space (Site L) → ℝ) (r : Space (Site L)) :
    ∑ z : W with z.val ∈ R, F z r = ∑ z ∈ R, pad F r z := by
  have hh : W.filter (· ∈ R) = R := filter_mem_eq_inter.trans (inter_eq_right.mpr hs)
  calc
    _ = ∑ z ∈ W, if z ∈ R then pad F r z else 0 := by
      rw [sum_filter,← sum_attach W]
      simp only [attach_eq_univ,pad,dite_eq_left (Subtype.property _)]
    _ = _ := by rw [← sum_filter,hh]

theorem label_sum (h : ∀ i, Z i ⊆ Q i) (F : Label Q → Space (Site L) → ℝ)
    (r : Space (Site L)) :
    ∑ z ∈ labels Q Z, F z r =
      ∑ i, ∑ z ∈ Z i, pad (fun v : Q i => F ⟨i,v⟩) r z := by
  rw [labels,sum_sigma]
  exact sum_congr rfl fun i _ => pad_sum (h i) _ _

theorem label_card (Q Z : ι → Finset (Site L)) :
    (labels Q Z).card ≤ ∑ i, (Z i).card := by
  rw [labels,card_sigma]
  refine sum_le_sum fun i _ => ?_
  exact card_le_card_of_injOn Subtype.val (fun z hz => (mem_filter.mp hz).2)
    Subtype.val_injective.injOn

def routes (G : ∀ i, Probe (Q i) n l) (z : Label Q) := (G z.1).edge z.2

theorem route_test {G : ∀ i, Probe (Q i) n l} {F : Label Q → Space (Site L) → ℝ}
    (h : Tested he n F (routes G) p x c) (i : ι) :
    Tested he n (fun z : Q i => F ⟨i,z⟩) (G i).edge p x c := by
  obtain ⟨N,hN,hF⟩ := h
  exact ⟨N,hN,fun z => hF ⟨i,z⟩⟩

end Hubbard.Flux

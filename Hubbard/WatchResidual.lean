module

public import Hubbard.WatchFamily
public import Hubbard.ResidualCounts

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
open Real
variable {ν : Measure (Space (Site L))} [IsProbabilityMeasure ν]
variable {Λ : Type} {H : ι × Site L → Set (Space (Site L))} {b w : ℝ}
open Cascade.Watch
variable {V : Λ → Watch (Space (Site L)) (ι × Site L)} {R T : Finset Λ}


def cells (Z : ι → Finset (Site L)) : Finset (ι × Site L) :=
  univ.filter (fun z => z.2 ∈ Z z.1)

def affected (H : ι × Site L → Set (Space (Site L))) (r : Space (Site L)) (i : ι) :=
  univ.filter (fun z => r ∈ H (i,z))

omit [Fintype ι] in
theorem mem_affected (j : ι) (z : Site L) :
    z ∈ affected H r j ↔ r ∈ H (j,z) := by simp [affected]

theorem cells_mono (h : ∀ j, Z j ⊆ Q j) : cells Z ⊆ cells Q :=
  fun z hz => mem_filter.mpr ⟨mem_univ _,h z.1 (mem_filter.mp hz).2⟩

theorem cells_card (Z : ι → Finset (Site L)) : ((cells Z).card:ℝ) = tally Z := by
  rw [cells,← sum_boole,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp

theorem affected_count (Z : ι → Finset (Site L)) (H : ι × Site L → Set (Space (Site L))) :
    common Z (affected H) = Counts.count (cells Z) H := by
  funext r
  rw [Counts.count,Counts.failed,cells,filter_filter,← sum_boole,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_boole]
  congr 2
  ext z
  simp [affected]



theorem rare_of_limited (h : Limited μ (cells Z) x k b H) : Rare μ x k b Z (affected H) := by
  intro ν hv hd
  rw [affected_count]
  exact h.count hd

theorem rare_price (hk : 0 ≤ k) (hd : k*exp (-w/8) ≤ d) (hm : 0 < M)
    (hb : 128*M ≤ exp (w/8)) (hw : 0 ≤ w) :
    k*exp (A*x-w/2) ≤ exp (A*x)*d/(128*M) := by
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ k*exp (A*x-w/2))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
  rw [mul_assoc,← exp_add,mul_left_comm (exp _) k,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hk



theorem watch_remains [IsProbabilityMeasure μ]
    (h : Watch.Family V R T (cells Q) μ x k w) (hZ : ∀ i, Z i ⊆ Q i)
    (hc : Levels n c C) (hn : Large n)
    (hd : k*exp (-w/8) ≤ d) (hm : 128*major n ≤ exp (w/8))
    (hl : exp x ≤ 2*(l:ℝ)) (hb : base G Z C ≤ exp x*d/8)
    (hq : tally Q ≤ k*exp (2*x+w)) (hw : tally (borders G Z) ≤ k*exp (x+w)) :
    Remains μ x k d (rest G Z C (affected (spoiled V R))
      (affected (exceptional V R T x))) := by
  have hk := zero_le_one.trans h.parents
  have h₁ := rare_price (A:=1) (x:=x) hk hd (show 0 < major n from exp_pos _) hm h.gap.pos.le
  have h₂ := rare_price (A:=2) (x:=x) hk hd (show 0 < major n from exp_pos _) hm h.gap.pos.le
  rw [one_mul] at h₁
  rw [show exp (2*x) = (exp x)^2 by rw [two_mul,exp_add,sq]] at h₂
  apply remains_of_rare hc hn ((mul_nonneg hk (exp_pos _).le).trans hd) hl hb
  · apply rare_of_limited
    exact (h.spoiled_bound (Subset.refl _) (by norm_num : (1:ℝ) ≤ 2)
      (by rw [cells_card];exact hq)).mono h₂
  · apply rare_of_limited
    have ht : ∀ i, borders G Z i ⊆ Q i := fun _ => filter_subset ..
    exact (h.spoiled_bound (cells_mono ht) le_rfl (by rw [cells_card,one_mul];exact hw)).mono (by simpa only [one_mul] using h₁)
  exact rare_of_limited ((h.exceptional_bound.reduce (cells_mono hZ)).mono h₁)


end Hubbard.Flux

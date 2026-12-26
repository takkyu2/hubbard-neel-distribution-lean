module

public import Hubbard.LocalFluxLoss
public import Hubbard.FluxLabels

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

def residual (G : ∀ i, Probe (Q i) n l) (Z P E : ι → Finset (Site L)) (C : ℝ) :=
  ∑ i, cost (Q i) (Z i) (P i) (E i) (shift (G i).offset) (1/l) C (major n)
    (Real.exp (-(n:ℝ)^102))

structure Priced (G : ∀ i, Probe (Q i) n l) (D : ι → κ → Finset (Site L)) (C x : ℝ)
    (J : ι → Finset κ) (price : κ → ℝ) : Prop where
  amount : ∀ j, ∑ i, cutPrice (Q i) (D i j) (shift (G i).offset) (1/l) C (major n) ≤ price j
  miss : ∀ j, ∑ i, (if j ∈ J i then fullFee (Q i) l n C else 0) ≤ powR x 3

theorem Priced.cost (h : Priced G D C x J price)
    (score : κ → Space (Site L) → ℝ) (π : Config κ) (r : Space (Site L)) :
    ∑ i, ∑ j, localFee (G i) (D i) C (J i) score π r j ≤ ∑ j, Cascade.loss x price score j π r := by
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : π j
  · simpa only [localFee,Cascade.loss,hj,ite_true] using h.amount j
  simp only [localFee,Cascade.loss,hj,ite_false]
  by_cases hh : 3/4 ≤ score j r
  · simp only [hh,ite_true]
    exact h.miss j
  simp [hh]

theorem Priced.estimate [DecidableEq ι] (hc : Levels n c C) (hm : UniformMesh c σ n m)
    (hL : Weave.side n ≤ L+3) (hf : Tested he n F (routes G) p x c)
    (hp : Priced G D C x J price) (hs : ∀ i, Z i ⊆ Q i)
    (hr : ∀ i, noticed (J i) score π r →
      Retained (G i) p c r (survive (Z i) (D i) univ π) (P i) (E i)) :
    |(∑ i, (G i).value (chart p C r)) -
      ∑ z ∈ survive (labels Q Z) (barriers Q D) univ π, F z r| ≤
      residual G Z P E C + ∑ j, Cascade.loss x price score j π r := by
  have hs' (i : ι) : survive (Z i) (D i) univ π ⊆ Q i := sdiff_subset.trans (hs i)
  rw [labels_survive,label_sum hs',← sum_sub_distrib]
  have ht i := local_estimate hc hm hL (route_test hf i) (hs i) (hr i)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) fun i _ => ht i).trans ?_)
  rw [sum_add_distrib]
  exact add_le_add le_rfl (hp.cost score π r)

end Hubbard.Flux

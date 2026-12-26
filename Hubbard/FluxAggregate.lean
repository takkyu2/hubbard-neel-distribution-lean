module

public import Hubbard.PricedLabels
public import Hubbard.RecoveredTests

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

def aggregate (G : ∀ i, Probe (Q i) n l) (p : Plane) (C x : ℝ) (r : Space (Site L)) :=
  (∑ i, (G i).value (chart p C r)) / Real.exp x

theorem aggregate_cont (G : ∀ i, Probe (Q i) n l) (p : Plane) (C x : ℝ) :
    Continuous (aggregate G p C x) := by
  unfold aggregate Probe.value pairing
  apply Continuous.div_const
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun z _ => continuous_const.mul
    (((model (G i).right).angle_cont _ _ C).sub ((model (G i).left).angle_cont _ _ C))

theorem aggregate_bound (G : ∀ i, Probe (Q i) n l) (p : Plane) (hc : 0 ≤ C)
    (ha : ∀ i, (1/(l:ℝ)) * ((Q i).card * (2*C)) ≤ powR x (1/10000) * Real.exp x)
    (r : Space (Site L)) :
    aggregate G p C x r ≤ Fintype.card ι * powR x (1/10000) := by
  rw [aggregate,div_le_iff₀ (Real.exp_pos _),mul_assoc]
  have h := sum_le_card_nsmul univ _ _ (fun i _ =>
    (le_abs_self _).trans (((G i).value_bound p hc r).trans (ha i)))
  simpa only [card_univ,nsmul_eq_mul] using h

def rest (G : ∀ i, Probe (Q i) n l) (Z : ι → Finset (Site L)) (C : ℝ)
    (P E : Space (Site L) → ι → Finset (Site L)) (r : Space (Site L)) :=
  residual G Z (P r) (E r) C

def Remains (μ : Measure (Space (Site L))) (x k d : ℝ) (f : Space (Site L) → ℝ) :=
  ∀ ν : Measure (Space (Site L)), IsProbabilityMeasure ν → Bias.Dominated μ ν (tiltCap x k) →
    Integrable f ν ∧ (∫ r, f r ∂ν) ≤ Real.exp x * d / 4

theorem Priced.recovery [DecidableEq ι] (hc : Levels n c C) (hm : UniformMesh c σ n m)
    (hL : Weave.side n ≤ L+3) (hf : Tested he n F (routes G) p x c)
    (hp : Priced G D C x J price) (hs : ∀ i, Z i ⊆ Q i) (ht : Tariff price w T x)
    (hr : ∀ r π i, noticed (J i) score π r →
      Retained (G i) p c r (survive (Z i) (D i) univ π) (P r i) (E r i))
    (hu : Remains μ x k d (rest G Z C P E)) :
    Recovery μ x k d T w score (labels Q Z) (barriers Q D) F
      (aggregate G p C x) price (rest G Z C P E) := by
  refine ⟨ht,?_,hu⟩
  intro r π
  rw [aggregate,mul_div_cancel₀ _ (Real.exp_pos x).ne']
  exact hp.estimate hc hm hL hf hs (hr r π)

end Hubbard.Flux

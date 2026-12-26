module

public import Hubbard.ExteriorClear
public import Hubbard.LocalBranch

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding price single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Hubbard.Electron.Record.Branch.Exterior
open Fermion Charge Exchange ChargeFlow Support Signal Set
variable {I : Type} [Fintype I]
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)}
    {r e T J v t u s R δ c : ℝ} {n d k m q N : ℕ}
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "K₀" => K he ω r e
local notation "𝒪" => Operator (Site L)
variable {D : Exterior (squareBox he) (K he (spinOrder (Site L)) r e) Ω I}
    {W : Operator (Site L) →L[ℝ] ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] ℝ}
    {i j : Site L} {A B : Operator (Site L)}

theorem insertion_runs {U : ℝ → 𝒪 →L[ℝ] ℝ}
    (h : Insertion he ω i U (fun _ _ => 0) T r e 0 24 q) :
    (tree he i 24).Runs T r 0 q (fun w t => U t (Charge.nested ω Λ i w)) (fun _ _ => 0) := by
  refine ⟨h.bounded,h.source,?_⟩
  intro w hw t ht
  have hd := h.evol w hw t ht
  rw [comm_evol he ω i r e 24,add_assoc] at hd
  exact hd

theorem opens_from_right (h : ∀ t ∈ Icc 0 1, Ready Λ K₀ Ω T (Z t))
    (hp : i ∈ Halo.grow Y n) (hy : Halo.grow Y (n+(N+1)) ⊆ Ω)
    (ha : Patch ω Λ (Halo.grow Y n) A) :
    Opens he Z N T r i (rightWord ω Λ A i) := by
  choose! U hu heq using fun t ht => (h t ht).follow hp hy ha
  refine ⟨fun w t s => U t s (Charge.nested ω Λ i w),fun t ht => insertion_runs (hu t ht),?_⟩
  intro w t ht
  dsimp only
  rw [heq t ht,rightWord,mul_assoc]

theorem opens_from_left (h : ∀ t ∈ Icc 0 1, Ready Λ K₀ Ω T (retro (Z t)))
    (hp : i ∈ Halo.grow Y n) (hy : Halo.grow Y (n+(N+1)) ⊆ Ω)
    (ha : Patch ω Λ (Halo.grow Y n) A) :
    Opens he Z N T r i (leftWord ω Λ A i) := by
  choose! U hu heq using fun t ht => (h t ht).follow hp hy ha.adjoint
  refine ⟨fun w t s => U t s (Charge.nested ω Λ i w),fun t ht => insertion_runs (hu t ht),?_⟩
  intro w t ht
  dsimp only
  rw [heq t ht,retro_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,leftWord]

end Hubbard.Electron.Record.Branch.Exterior

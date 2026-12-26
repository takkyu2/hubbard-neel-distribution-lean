module

public import Hubbard.ClusterRates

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

variable {τ : Timing} {β : ℝ}

variable {ι : Type} {S : Finset ι} {Y₀ : ι → Finset (Site L)}
    {Q₀ : ι → Operator (Site L)} {a b ν : ℝ} {ψ : Ket (Site L)}

local notation "E₀" => energy Λ ω r 1 ψ
local notation "G₀" => K he ω r (energy Λ ω r 1 ψ)

variable [Fintype ι]

theorem Bounds.order (h : Bounds τ d t R b ν) (hg : Ground Λ ω r 1 ψ)
    (hf : ∀ i, ∀ c : ℝ, 0 ≤ c → Feasible he (Y₀ i) τ r (ν*(c+t)) c)
    (hm : ∀ i, (Y₀ i).card ≤ m) (hp : ∀ x, (Cube.labels Y₀ x).card ≤ k)
    (hn : m*(2*(padding τ+padding τ)+1)^2*k < N)
    (hc : ∀ i, ShortSum Λ (Y₀ i) d (Q₀ i) R) (hs : ∀ i, IsSelfAdjoint (Q₀ i)) :
    t • (∑ i, Q₀ i) ≤ (Fintype.card ι * (3*(t*b)^2)) • (1 : 𝒪) +
      (N*(2*τ.span)) • G₀ := by
  obtain ⟨f,hd⟩ := separate_colors hm hp _ hn
  let s (z : Fin N) := Finset.univ.filter fun i => f i = z
  have hall {M : Type} [AddCommMonoid M] (g : ι → M) :
      ∑ z, ∑ i ∈ s z, g i = ∑ i, g i :=
    Finset.sum_fiberwise_of_maps_to (g:=f) (fun _ _ => Finset.mem_univ _) _
  have hcard : ∑ z, ((s z).card:ℝ) = Fintype.card ι := by
    simpa using hall (fun _ => (1:ℝ))
  have hsa (z) : IsSelfAdjoint (∑ i ∈ s z, Q₀ i) := by
    rw [isSelfAdjoint_iff,star_sum]
    exact Finset.sum_congr rfl fun i _ => hs i
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun z _ =>
    h.separated hg (fun i _ => hf i) (hd z) (fun i _ => hc i) (hsa z)
  change (∑ z, t • (∑ i ∈ s z, Q₀ i)) ≤
    ∑ z, ((((s z).card:ℝ) * (3*(t*b)^2)) • (1 : 𝒪) + (2*τ.span) • G₀) at hu
  rw [← Finset.smul_sum,hall,Finset.sum_add_distrib,← Finset.sum_smul,← Finset.sum_mul,hcard,
    ← Finset.sum_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact hu

theorem Bounds.measure (h : Bounds τ d t R b ν) (hg : Ground Λ ω r 1 ψ)
    (hf : ∀ i, ∀ c : ℝ, 0 ≤ c → Feasible he (Y₀ i) τ r (ν*(c+t)) c)
    (hm : ∀ i, (Y₀ i).card ≤ m) (hp : ∀ x, (Cube.labels Y₀ x).card ≤ k)
    (hn : m*(2*(padding τ+padding τ)+1)^2*k < N)
    (hc : ∀ i, ShortSum Λ (Y₀ i) d (Q₀ i) R) (hs : ∀ i, IsSelfAdjoint (Q₀ i))
    {φ : Ket (Site L)} (hv : Half ω φ) (hu : mass φ = 1) :
    t * |(ev φ (∑ i, Q₀ i)).re| ≤ Fintype.card ι * (3*(t*b)^2) +
      N*(2*τ.span) * (energy Λ ω r 1 φ - E₀) := by
  have hh (i) : ShortSum Λ (Y₀ i) d (-Q₀ i) R := by simpa using (hc i).scale (-1)
  have h₁ := Cube.measured Λ ω r 1 E₀ (h.order hg hf hm hp hn hc hs) hv hu
  have h₂ := Cube.measured Λ ω r 1 E₀ (h.order hg hf hm hp hn hh (fun i => (hs i).neg)) hv hu
  have he (A : 𝒪) : ev φ (-A) = -ev φ A := by
    simp only [ev,Matrix.neg_mulVec,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  rw [Finset.sum_neg_distrib,he,Complex.neg_re,mul_neg] at h₂
  conv_lhs => lhs; rw [← abs_of_pos h.source]
  rw [← abs_mul]
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

end Hubbard.Electron.Record.Branch.Exterior

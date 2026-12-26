module

public import Hubbard.ClusterOrder
public import Hubbard.Grouping
public import Hubbard.CurrentForm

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

theorem make_cluster (hs : ShortSum Λ Y d A R) (hh : (K₀)ᴴ = K₀)
    (ht : 0 < t) (hy : Halo.grow Y (padding τ) ⊆ Ω)
    (hw : R * 2^d ≤ b) (hcost : R * ((2*τ.scale)^d * ν) ≤ b)
    (hf : ∀ c : ℝ, 0 ≤ c → Feasible he Y τ r (ν*(c+t)) c) :
    Cluster Λ K₀ τ t b Ω A := by
  have hsub := (Halo.self _ _).trans hy
  refine ⟨hs.near.mono hsub,fun hd => hs.protect (Disjoint.mono_left hsub hd),
    hs.sign,hs.entry.mono hw,?_⟩
  intro I _ D L R' h
  have ha := h.short (hf D.gap D.gap_nonneg) hy hh hs
  refine (le_abs_self _).trans (ha.trans ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcost (add_nonneg D.gap_nonneg ht.le)

structure Bounds (τ : Timing) (d : ℕ) (t R b ν : ℝ) : Prop where
  left : 0 ≤ τ.before (3*τ.depth)
  right : 0 ≤ τ.after (3*τ.depth)
  source : 0 < t
  unit : 1 ≤ b
  short : t*b ≤ 1
  absolute : R * 2^d ≤ b
  relative : R * ((2*τ.scale)^d * ν) ≤ b

local notation "E₀" => energy Λ ω r 1 ψ
local notation "G₀" => K he ω r (energy Λ ω r 1 ψ)

theorem Bounds.separated (h : Bounds τ d t R b ν) (hg : Ground Λ ω r 1 ψ)
    (hf : ∀ i ∈ S, ∀ c : ℝ, 0 ≤ c → Feasible he (Y₀ i) τ r (ν*(c+t)) c)
    (hd : Set.PairwiseDisjoint (↑S) (fun i => Halo.grow (Y₀ i) (padding τ)))
    (hc : ∀ i ∈ S, ShortSum Λ (Y₀ i) d (Q₀ i) R)
    (hs : IsSelfAdjoint (∑ i ∈ S, Q₀ i)) :
    t • (∑ i ∈ S, Q₀ i) ≤ (S.card * (3*(t*b)^2)) • (1 : 𝒪) + (2*τ.span) • G₀ := by
  have hh : (G₀)ᴴ = G₀ := (at_bottom hg).isHermitian
  have hl : τ.before (3*τ.depth) ≤ τ.span := le_add_of_nonneg_right h.right
  have hr : τ.after (3*τ.depth) ≤ τ.span := le_add_of_nonneg_left h.left
  refine Cluster.order (hg.legs_psd zero_lt_one) hh (h.left.trans hl) hl hr h.unit h.source
    h.short hd ?_ hs
  intro i hi
  exact make_cluster (hc i hi) hh h.source (Finset.Subset.refl _) h.absolute h.relative (hf i hi)

variable [Fintype ι]

theorem disjoint_extension {T : Finset (Site L)}
    (hd : Disjoint Y (Halo.grow T (n+n))) :
    Disjoint (Halo.grow Y n) (Halo.grow T n) := by
  rw [Finset.disjoint_left]
  intro i hy ht
  obtain ⟨j,hj,hi⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp ht
  exact Finset.disjoint_left.mp hd hj
    (Finset.mem_biUnion.mpr ⟨k,hk,Halo.triangle hk' (Halo.symm hi)⟩)

theorem separate_colors (hm : ∀ i, (Y₀ i).card ≤ m)
    (hp : ∀ x, (Cube.labels Y₀ x).card ≤ k) (j : ℕ)
    (hn : m*(2*(j+j)+1)^2*k < N) :
    ∃ f : ι → Fin N, ∀ z, Set.PairwiseDisjoint (↑(Finset.univ.filter fun i => f i = z))
      (fun i => Halo.grow (Y₀ i) j) := by
  obtain ⟨f,hf⟩ := Signal.coloring (Nat.zero_le _ |>.trans_lt hn)
    (fun i => (Signal.clashes_bound (j:=j+j) hm hp i).trans_lt hn) Finset.univ
  refine ⟨f,?_⟩
  intro z i hi l hl hil
  exact disjoint_extension (hf i (Finset.mem_univ _) l (Finset.mem_univ _) hil
    ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hl).2.symm))

end Hubbard.Electron.Record.Branch.Exterior

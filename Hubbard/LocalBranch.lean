module

public import Hubbard.CircuitPatch
public import Hubbard.OpenModes

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


variable {i : X} {S : Finset X}
open Record
variable {x y : X}
open Mask
variable {o} {G : Lattice X} {d m n : ℕ}

variable {b b' c : ℝ}

open ChargeFlow Support
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {Y Ω : Finset (Site L)} {V : Operator (Site L)} {p : Site L}
local notation "Λ" => squareBox he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {W : Operator (Site L) →L[ℝ] E} {T r e R J : ℝ} {q : ℕ}

variable {δ : ℝ}

variable {a : Bond L} {x₀ y₀ : Site L}

open Set
variable {N : ℕ} {u P : ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] E}
local notation "H₀" => K he ω r e
local notation "Hs" => spinGenerator he ω

variable {v t : ℝ} {f g : ℝ → E}

variable {U : Operator (Site L)} {l j₀ : ℕ}
  {F : ℝ → Operator (Site L) →L[ℝ] Operator (Site L) →L[ℝ] E}

variable {M : Operator (Site L)} {D : Finset (Site L)}



/-- No evolution equation is requested for an observable outside Ω. -/
structure LocalStage (he : Even (L+3)) (ω : Ordering (Site L))
    (Ω : Finset (Site L)) (Z : ℝ → Operator (Site L) →L[ℝ] E)
    (N : ℕ) (T r e u : ℝ) : Prop where
  bound : ∀ k B, Circuit ω (squareBox he) Ω k B → ∀ t ∈ Icc 0 1, ‖Z t B‖ ≤ 1
  evolve : ∀ B, Patch ω (squareBox he) Ω B → Aligned B → ∀ t ∈ Icc 0 1,
    HasDerivAt (fun z => Z z B) (Z t (u • bracket (K he ω r e) B)) t
  openPair : ∀ B, Patch ω (squareBox he) Ω B → ∀ p ∈ Ω, Flips p B →
      Opens he Z N T r p (rightWord ω (squareBox he) B p) ∧
      Opens he Z N T r p (leftWord ω (squareBox he) B p)

def patches (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L)) (n : ℕ)
    (Z : ℝ → Operator (Site L) →L[ℝ] E) (k : ℕ) : Set (ℝ → E) :=
  {f | ∃ B, Patch ω (squareBox he) (Halo.grow Y (n+k)) B ∧ f = fun t => Z t B}

def markedAt (he : Even (L+3)) (ω : Ordering (Site L)) (Y : Finset (Site L)) (n : ℕ)
    (Z : ℝ → Operator (Site L) →L[ℝ] E) (k : ℕ) : Set (ℝ → E) :=
  {f | ∃ B, Marked ω (squareBox he) (Halo.grow Y (n+k)) B ∧ f = fun t => Z t B}

omit [CompleteSpace E] in
theorem Opens.local_branch {D : Path L → Operator (Site L)}
    (h : Opens he Z N T r p D) (hp : price 24 (N+1) ≤ P)
    (hd : ∀ w, Patch ω Λ (Halo.grow Y (n+l+w.length)) (((24:ℝ)^w.length)⁻¹ • D w)) :
    Branch (patches he ω Y n Z) N T P r l (fun t => Z t (D [])) := by
  obtain ⟨g,hr,hg⟩ := h
  refine ⟨Path L,tree he p 24,[],g,rfl,by norm_num [tree,depth],by simp [tree],?_,
    hr,fun t ht => (hg [] t ht).symm,?_⟩
  · intro w hw
    exact (tree_cost he p 24 (N+1) w hw).trans
      (mul_le_mul_of_nonneg_right hp ((tree he p 24).nonneg w))
  intro w hw _
  have hk : 0 < w.length := by
    cases w with
    | nil => norm_num [tree,depth] at hw
    | cons => simp
  let A := ((24:ℝ)^w.length)⁻¹ • D w
  have hu : Patch ω Λ (Halo.grow Y (n+(l+w.length))) A := by
    rw [← Nat.add_assoc];exact hd w
  refine ⟨hk,fun t => Z t A,⟨A,hu,rfl⟩,?_⟩
  intro t ht
  rw [hg w t ht]
  change _ = |(24:ℝ)|^w.length • Z t (((24:ℝ)^w.length)⁻¹ • D w)
  rw [map_smul,abs_of_pos (by norm_num : (0:ℝ)<24),smul_inv_smul₀ (by positivity)]



omit [CompleteSpace E] in
theorem LocalStage.hierarchy (h : LocalStage he ω (Halo.grow Y (n+N)) Z N T r e u)
    (hu : 0 ≤ u) (hp : price 24 (N+1) ≤ P) (hm : 32*((Halo.grow Y (n+N)).card:ℝ) ≤ P) :
    Hierarchy (patches he ω Y n Z) (markedAt he ω Y n Z) N T P r u := by
  constructor
  · rintro k hk _ ⟨B,hB,rfl⟩ t ht
    obtain ⟨l,hc⟩ := (hB.mono (Halo.grow_mono Y (Nat.add_le_add_left hk n))).price
    have hh := hc.norm_map (Z t).toLinearMap zero_le_one (fun _ _ _ hb => h.bound _ _ hb t ht)
    exact hh.trans (by norm_num)
  · rintro k hk _ ⟨B,⟨hB,p,hi,hs⟩,rfl⟩
    have hS := Halo.grow_mono Y (Nat.add_le_add_left hk n)
    obtain ⟨ha,hb⟩ := h.openPair B (hB.mono hS) p (hS hi) hs
    refine ⟨_,_,ha.local_branch (n:=n) (l:=k) hp (hB.right hi),
      hb.local_branch hp (hB.left hi),?_⟩
    intro t _
    rw [← map_add,← separate hs ω Λ]
  rintro k hk _ ⟨B,hB,rfl⟩
  by_cases ha : Aligned B
  · right
    have hS := Halo.grow_mono Y (Nat.add_le_add_left hk.le n)
    have hp' : 32*((Halo.grow Y (n+k)).card:ℝ) ≤ P := by
      exact le_trans (by have := Finset.card_le_card hS;gcongr) hm
    obtain ⟨I,hI,c,v,hv,hc,hd⟩ := hB.expand ha r e u P hu hp'
    refine ⟨I,hI,c,fun j t => Z t (v j),?_,hc,?_⟩
    · intro j
      exact ⟨v j,by rw [← Nat.add_assoc];exact hv j,rfl⟩
    intro t ht
    have H := h.evolve B (hB.mono hS) ha t ht
    rw [hd,map_sum] at H
    simp only [map_smul] at H
    exact H
  exact Or.inl ⟨B,⟨hB,hB.fast ha⟩,rfl⟩


end Charge
end Hubbard.Electron

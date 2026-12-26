module

public import Hubbard.AngularSpan

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {f g : D → ℂ} {A B : ℝ}
variable {ι κ : Type} {S : Scope X D} {C : D → Prop}
  {i l : ι} {j k K : ℕ} {c ε ρ a u e : ℝ} {T : Finset ι}

/-- Scalar data in a local frame. The two components in a plane are
encoded by s. The remaining transverse component is x. -/
structure Panel (ι D : Type) where
  s : D → ι → ℂ
  x : D → ι → ℂ
  L : ℕ → Finset ι
  tag : ℕ → ι
  d : ℕ
  r : ℕ
  h : ℕ
  mem : ∀ j < r, tag j ∈ L j

namespace Panel
variable (P : Panel ι D)

def base (t : D) (i : ι) := raw (P.s t i)

def coeff [DecidableEq ι] (j : ℕ) (T : Finset ι) (t : D) :=
  ticket P.d P.r P.h P.L j T (P.base t)

def term [DecidableEq ι] (j : ℕ) (i : ι) (t : D) :=
  P.coeff j {i} t * (P.x t i / 64)

def point [DecidableEq ι] (j : ℕ) (t : D) := P.term j (P.tag j) t

def primitive [DecidableEq ι] (t : D) := ∑ j ∈ range P.r, P.point j t

def defect [DecidableEq ι] (t : D) := remaining P.d P.r P.h P.L (P.base t)

theorem sum_coeff [DecidableEq ι] (t : D) :
    (∑ j ∈ range P.r, P.coeff j ∅ t) = 1 - P.defect t :=
  ticket_sum _ _ _ _ _

structure Valid [DecidableEq ι] (S : Scope X D) (C : D → Prop) (A : ℝ) : Prop where
  nn : 0 ≤ A
  controls : ∀ j < P.r, ∀ T : Finset ι, T.card ≤ 2 → Coeff S C (P.coeff j T) A
  error : ∀ t, C t → ‖P.defect t‖ ≤ (1/2)^P.h

variable [DecidableEq ι] [Fintype ι] {P}
theorem prepare (hw : Working c ε S.σ ρ)
    (ht : Ready (total S.σ) (freeCost ε) ρ P.d n a u e P.r K)
    (hl : Strips P.L P.r n)
    (hs : ∀ t i, Modest (P.s t i)) (ha : ∀ t, C t → Fits K c (P.s t))
    (hf : ∀ θ i, Carrier (S.waves θ) (price S.σ) S.σ
      (fun t => realInput θ (P.s t i))) :
    P.Valid S C (massFactor ι K (limitCost a u K)) := by
  have hu := zero_le_one.trans ht.charge
  have hp : 0 ≤ limitCost a u K := by unfold limitCost;positivity
  refine ⟨massFactor_nn _ _ hp,?_,fun t hc =>
    (ht.remainder hl P.h).raw_bound hw (hs t) (ha t hc)⟩
  intro j hj T hT
  let F := fun ζ t => ticket P.d P.r P.h P.L j T (line c (P.s t) ζ)
  refine ⟨F,?_,?_,?_⟩
  · exact PositivePowers.oscillation (b:=P.base) (c:=fun t i => move c (P.s t i))
      P.d P.r P.h P.L j T
  · funext t
    simp only [F,line_zero,coeff]
    rfl
  intro θ
  obtain ⟨g,hg,he⟩ := (ht.absorb hl hj hT P.h).on_turn hw hp (S.law θ) hs (hf θ)
  exact ⟨g,hg,fun t hc => he t (ha t hc)⟩
end Panel

end Hubbard.Trig

module

public import Hubbard.LocalPulse
public import Hubbard.ProbeDecay

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}


open Support
variable {i : X} {S : Finset X}
open ChargeFlow
variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {r e T P u : ℝ} {m N n l : ℕ} {B₀ : Operator (Site L)} {F : Finset (Site L)}
local notation "Λ" => squareBox he

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ℝ → Operator (Site L) →L[ℝ] E} {p : Site L} {f : ℝ → E}



variable (ω W) in
def signals (m k : ℕ) : Set (ℝ → E) :=
  {f | ∃ B, Test ω (m+2*k) B ∧ f = fun t => W t B}

variable (ω W) in
def flipsAt (m k : ℕ) : Set (ℝ → E) :=
  {f | ∃ B, Fast ω (m+2*k) B ∧ f = fun t => W t B}

variable (he W) in
def Opens (N : ℕ) (T r : ℝ) (p : Site L) (V : Path L → Operator (Site L)) : Prop :=
  ∃ g : Path L → ℝ → ℝ → E,
    (∀ t ∈ Icc 0 1, (tree he p 24).Runs T r 0 (N+1) (fun w => g w t) (fun _ _ => 0)) ∧
    ∀ w, ∀ t ∈ Icc 0 1, g w t T = W t (V w)



omit [CompleteSpace E] in
theorem Opens.branch {V : Path L → Operator (Site L)}
    (h : Opens he W N T r p V) (hp : price 24 (N+1) ≤ P)
    (hv : ∀ w, Test ω (m+2*l+2*w.length) (((24:ℝ)^w.length)⁻¹ • V w)) :
    Branch (signals ω W m) N T P r l (fun t => W t (V [])) := by
  obtain ⟨g,hr,hg⟩ := h
  refine ⟨Path L,tree he p 24,[],g,rfl,by norm_num [tree,depth],by simp [tree],?_,
    hr,fun t ht => (hg [] t ht).symm,?_⟩
  · intro w hw
    exact (tree_cost he p 24 (N+1) w hw).trans
      (mul_le_mul_of_nonneg_right hp ((tree he p 24).nonneg w))
  intro w hw _
  have hd : 0 < w.length := by
    cases w with
    | nil => norm_num [tree,depth] at hw
    | cons => simp
  let Y := ((24:ℝ)^w.length)⁻¹ • V w
  have hu : Test ω (m+2*(l+w.length)) Y := by
    rw [mul_add,← add_assoc]
    exact hv w
  refine ⟨hd,fun t => W t Y,⟨Y,hu,rfl⟩,?_⟩
  intro t ht
  rw [hg w t ht]
  change _ = |(24:ℝ)|^w.length • W t (((24:ℝ)^w.length)⁻¹ • V w)
  rw [map_smul,abs_of_pos (by norm_num : (0:ℝ)<24),smul_inv_smul₀ (by positivity)]



/-- Assumptions on an observation interval along which the insertion may
move. The two auxiliary intervals transport one odd operator at a time. -/
structure Stage (he : Even (L+3)) (ω : Ordering (Site L))
    (W : ℝ → Operator (Site L) →L[ℝ] E) (m N : ℕ) (T r e u : ℝ) : Prop where
  bound : ∀ l ≤ N, ∀ B, Test ω (m+2*l) B → ∀ t ∈ Icc 0 1, ‖W t B‖ ≤ 1
  evolve : ∀ l < N, ∀ B, Test ω (m+2*l) B → Aligned B →
    ∀ t ∈ Icc 0 1,
      HasDerivAt (fun z => W z B) (W t (u • bracket (K he ω r e) B)) t
  openPair : ∀ l ≤ N, ∀ B, Test ω (m+2*l) B →
    ∀ p, Flips p B → Meets ω (m+2*l) B p →
      Opens he W N T r p (rightWord ω (squareBox he) B p) ∧
      Opens he W N T r p (leftWord ω (squareBox he) B p)


end Charge
end Hubbard.Electron

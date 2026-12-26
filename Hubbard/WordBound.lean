module

public import Hubbard.Extraction

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Cube
open Circuit Flip
variable {m : ℕ} {I : Type} [Fintype I]
open Support Current
variable {N k n : ℕ} {L : ℕ} (he : Even (L+3)) (t u e : ℝ)

def expense (N k n : ℕ) (u τ c : ℝ) : ℝ := 2^n/τ^(N+k)*(c*(4/u)^N)

def precision (N k n : ℕ) (u τ c r d : ℝ) : ℝ :=
  c*(4/u)^N * 2^(2*N) / r^(N+k) * (2*τ/d)^n

theorem realize {P : Operator (Site L)} {Ω : Set (Site L)} {c r d τ : ℝ}
    (hu : 0 < u)
    (hp : Cost (generators (squareBox he) t u e) Ω P N k c)
    (hr : 0 < r) (hk : 4*N*r*Support.rate t u ≤ 1/2) (hc : 4*|u| * r ≤ 1/2)
    (hτ : 0 < τ) (hd : τ < d) (hn : (n:ℝ)*d < r) :
    ∃ F : Test (Site L) (2*N*n), F.Local Ω ∧
      F.variation ≤ expense N k n u τ c ∧
      ‖error (squareBox he) t u e τ (N*n) P F 1‖ ≤ precision N k n u τ c r d := by
  let s : ℝ := ((N*n:ℕ):ℝ)*τ
  have hs : (‖(s:ℂ)‖+3*N*r)*Support.rate t u ≤ 1/2 := by
    apply le_trans _ hk
    apply mul_le_mul_of_nonneg_right _ (rate_nonneg t u)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ s by unfold s; positivity)]
    unfold s
    rw [Nat.cast_mul]
    have he' : (n:ℝ)*τ ≤ r :=
      (mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg n)).trans hn.le
    nlinarith only [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg N)]
  obtain ⟨F,Q,hf,hv,ho,ha⟩ := Test.transport_quantify he t u e hu hp hr hs hc hτ hd hn
  rw [← Nat.cast_mul] at ho
  refine ⟨F,hf,hv,?_⟩
  rw [error_transport _ _ _ _ _ _ (Nat.mul_assoc 2 N n) hf ho]
  exact ha

/-- Scalar inequalities for a common test mesh and truncation radius.
Here n is the extrapolation order, j the extra spatial radius. -/
structure Admissible (N k n M b j : ℕ) (t u h τ c W r d : ℝ) : Prop where
  repulsive : 0 < u
  radius : 0 < r
  time : 4*N*r*Support.rate t u ≤ 1/2
  cell : 4*|u| * r ≤ 1/2
  step : 0 < τ
  increment : τ < d
  range : (n:ℝ)*d < r
  coefficient : 0 ≤ c
  cost : 0 ≤ W
  source : 0 ≤ h
  action : ((2*N*n+N*n:ℕ):ℝ)*|τ| * (8*(Support.rate t u*(M+1))) ≤ 1/2
  rare : toll M (h*W*b) ≤ 1
  extra : (M:ℝ)*slope j b (2*h*W) ≤ 1

variable {N k n M b j : ℕ} {h τ c W r d : ℝ}

theorem words_order
    (par : Admissible N k n M b j t u h τ c W r d)
    (hg : (generator (squareBox he) t u e).PosSemidef)
    (Y : I → Finset (Site L)) (Z : I → Operator (Site L))
    (hz : IsSelfAdjoint (Complex.I • ∑ i, Z i))
    (hP : ∀ i, Support.In (spinOrder _) (Y i)
      (act (shiba (squareBox he) (spinOrder _)) (Z i)))
    (hc : ∀ i, Cost (generators (squareBox he) t u e) (Y i) (Z i) N k c)
    (hw : ∀ i, ‖Z i‖ + expense N k n u τ c ≤ W)
    (hb : ∀ x, (labels Y x).card ≤ b) (hm : ∀ i, (Y i).card ≤ M) :
    h • (Complex.I • ∑ i, Z i) ≤
      baseCost (Fintype.card I) j M (2*h*W) (h*W*b) (h*precision N k n u τ c r d) •
        (1 : Operator (Site L)) + ((2*N*n:ℕ)*τ) • generator (squareBox he) t u e := by
  choose F hf hv h1 using fun i =>
    realize he t u e par.repulsive (hc i) par.radius par.time par.cell par.step
      par.increment par.range
  have hs (i : I) : ((2*N*n+N*n:ℕ):ℝ)*|τ| * (8*size_rate (Y i) t u) ≤ 1/2 := by
    apply le_trans _ par.action
    unfold size_rate
    have hr := rate_nonneg t u
    gcongr
    exact hm i
  have hη : 0 ≤ precision N k n u τ c r d := by
    have hc' := par.coefficient
    have hu' := par.repulsive
    have ht' := par.step
    have hd' := ht'.trans par.increment
    have hr' := par.radius
    unfold precision
    positivity
  have hw' (i : I) : ‖Z i‖ + (F i).variation ≤ W :=
    (add_le_add le_rfl (hv i)).trans (hw i)
  have ht := table_bound Y par.repulsive.le par.step.le hg hP hf hs hw' par.cost par.source
    hη h1 hb hm par.rare par.extra
  exact main_order (squareBox he) t u e τ (N*n) (Nat.mul_assoc 2 N n) hg hz ht

end Cube
end Record
end Hubbard.Electron

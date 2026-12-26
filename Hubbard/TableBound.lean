module

public import Hubbard.Bundle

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
variable {L : ℕ} {he : Even (L+3)} {P : Operator (Site L)} {T : Test (Site L) m}
  {Y : Finset (Site L)} {t u e τ h W : ℝ} {d : ℕ}

theorem Tested.le {A : Family (m:=m) (Site L)} {q r : ℝ}
    (hd : Tested he Y (m:=m) A q) (hq : q ≤ r) :
    Tested he Y A r :=
  fun φ b hb hp => (hd φ b hb hp).trans (mul_le_mul_of_nonneg_left hq hb)

theorem error_test
    (hP : Support.In (spinOrder _) Y (act (shiba (squareBox he) (spinOrder _)) P))
    (hF : T.Local Y)
    (hs : ((m+d:ℕ):ℝ)*|τ| * (8*size_rate Y t u) ≤ 1/2)
    (hw : ‖P‖ + T.variation ≤ W) :
    Tested he Y (error (squareBox he) t u e τ d P T) (2*W) := by
  have hs' : (m:ℝ)*|τ| * (8*size_rate Y t u) ≤ 1/2 := by
    apply le_trans _ hs
    have hq := size_rate_nonneg t u Y
    gcongr
    exact Nat.le_add_right ..
  have hv (i : T.I) : Local Y (lift (T.mask i)) := by
    intro x hx a l
    simp only [lift,(hF i l (x,a)).2 hx,ite_true]
  have hx := Tested.sum fun i => (ratio_test t u e τ he Y (hv i) hs').smul (T.coeff i)
  refine ((placed_test t u e τ he Y d hP hs).sub hx).le ?_
  simp only [Complex.norm_real,Real.norm_eq_abs,← Finset.sum_mul]
  unfold Test.variation at hw
  linarith

theorem scaled_test
    (hP : Support.In (spinOrder _) Y (act (shiba (squareBox he) (spinOrder _)) P))
    (hF : T.Local Y)
    (hs : ((m+d:ℕ):ℝ)*|τ| * (8*size_rate Y t u) ≤ 1/2)
    (hw : ‖P‖ + T.variation ≤ W) (hh : 0 ≤ h) :
    Tested he Y (((h:ℂ)*Complex.I) • error (squareBox he) t u e τ d P T) (2*h*W) := by
  apply ((error_test (e:=e) hP hF hs hw).smul _).le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh,Complex.norm_I]
  exact le_of_eq (by ring)

variable {F : I → Test (Site L) m} {Z : I → Operator (Site L)}
    {M n b : ℕ} {η : ℝ}

theorem table_bound (Y : I → Finset (Site L))
    (hu : 0 ≤ u) (hτ : 0 ≤ τ) (hg : (generator (squareBox he) t u e).PosSemidef)
    (hP : ∀ i, Support.In (spinOrder _) (Y i)
      (act (shiba (squareBox he) (spinOrder _)) (Z i)))
    (hF : ∀ i, (F i).Local (Y i))
    (hs : ∀ i, ((m+d:ℕ):ℝ)*|τ| * (8*size_rate (Y i) t u) ≤ 1/2)
    (hw : ∀ i, ‖Z i‖ + (F i).variation ≤ W) (hW : 0 ≤ W) (hh : 0 ≤ h)
    (hη : 0 ≤ η)
    (h1 : ∀ i, ‖error (squareBox he) t u e τ d (Z i) (F i) 1‖ ≤ η)
    (hb : ∀ x, (labels Y x).card ≤ b) (hm : ∀ i, (Y i).card ≤ M)
    (hsc : toll M (h*W*b) ≤ 1) (hβ : (M:ℝ)*slope n b (2*h*W) ≤ 1) :
    ‖Flow.U (-generator (squareBox he) t u e) (m*τ) *
      exp (∑ i, ((h:ℂ)*Complex.I) • charge (squareBox he) t u e τ d (Z i))‖ ≤
      Real.exp (baseCost (Fintype.card I) n M (2*h*W) (h*W*b) (h*η)) := by
  have hf := weights h F Y hF (fun i => (le_add_of_nonneg_left
    (norm_nonneg _)).trans (hw i)) hW hb hh
  have hi := identity h F (squareBox he) t u e τ d Z
  have hc := paid (η:=h*η) Y
    (fun i => scaled_test (e:=e) (hP i) (hF i) (hs i) (hw i) hh)
    (by positivity) (by positivity) (by
      intro i
      rw [Pi.smul_apply,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hh,Complex.norm_I,mul_one]
      exact mul_le_mul_of_nonneg_left (h1 i) hh)
    hb hm (fun i => ⟨_,local_signs F Y hF i,hm _⟩) (by positivity) hf hsc hβ
  have ha := contraction (factor h F) (signs F) (squareBox he) t u e τ hu hτ hg
  have hx := Flip.interpolate (regular_source _ _) hi
    (by simpa only [Motion.U,one_smul] using ha) hc 1
  rwa [first,budget_one] at hx

end Cube
end Record
end Hubbard.Electron

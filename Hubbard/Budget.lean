module

public import Hubbard.Affected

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

def toll (M : ℕ) (r : ℝ) : ℝ := 2*r*Real.exp 1*(M+1)

def slope (n b : ℕ) (q : ℝ) : ℝ := (((2*n+1:ℕ)^2:ℕ):ℝ)*b*q

def baseCost (N n M : ℕ) (q r η : ℝ) : ℝ := N*(η+2/8^n*q+3*toll M r*q)

def budget (N n M b : ℕ) (q r η : ℝ) (s : Signs X m) : ℝ :=
  baseCost N n M q r η + (marked s).card*slope n b q

theorem budget_one (N n M b : ℕ) (q r η : ℝ) :
    budget N n M b q r η (1 : Signs X m) = baseCost N n M q r η := by
  simp [budget,marked_one]

variable {N n M b : ℕ} {q r η : ℝ}

omit [Fintype I] in
theorem budget_source (hq : 0 ≤ q) (hβ : (M:ℝ)*slope n b q ≤ 1)
    {k : I → Signs X m} (hk : ∀ i, ∃ T : Finset X, Local T (k i) ∧ T.card ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : I) (s : Signs X m) :
    budget N n M b q r η (k i*s)*t ≤ budget N n M b q r η s*t+1 := by
  obtain ⟨T,hT,hm⟩ := hk i
  have ha : ((marked (k i*s)).card:ℝ) ≤ (marked s).card+(M:ℝ) := by
    exact_mod_cast (marked_card hT s).trans (Nat.add_le_add_left hm _)
  have hb : 0 ≤ slope n b q := by unfold slope; positivity
  have hh := mul_le_mul_of_nonneg_right ha hb
  rw [add_mul] at hh
  unfold budget
  have hp := mul_le_mul_of_nonneg_right (hh.trans
    (add_le_add le_rfl hβ)) ht.1
  linarith [ht.2]

omit [Fintype X] in
theorem scale_bound {Y : Finset X} (hr : 0 ≤ r) (hy : Y.card ≤ M) :
    scale Y 1 r ≤ toll M r := by
  unfold scale toll
  gcongr

theorem sum_op {S B : Type} [Fintype S] [NormedRing B] [NormedAlgebra ℂ B]
    (P : (S → B) →L[ℂ] (S → B)) (D : I → S → B) (z : ℂ) (f : S → B) (s : S) :
    Flip.op P (∑ i, D i) z f s = ∑ i, Flip.op P (D i) z f s := by
  simp only [Flip.op,Finset.sum_mul,map_sum,Finset.sum_apply]

variable {L : ℕ} {he : Even (L+3)} {D : I → Family (m:=m) (Site L)}
  {J : Type} [Fintype J] {a : J → ℝ} {k : J → Signs (Site L) m}

theorem paid (Y : I → Finset (Site L))
    (hd : ∀ i, Tested he (Y i) (D i) q) (hq : 0 ≤ q)
    (hη : 0 ≤ η) (h1 : ∀ i, ‖D i 1‖ ≤ η)
    (hb : ∀ x, (labels Y x).card ≤ b) (hm : ∀ i, (Y i).card ≤ M)
    (hk : ∀ i, ∃ T : Finset (Site L), Local T (k i) ∧ T.card ≤ M)
    (hr : 0 ≤ r) (hw : ∀ x, weightOn a k x ≤ r)
    (hsc : toll M r ≤ 1) (hβ : (M:ℝ)*slope n b q ≤ 1) :
    Controls (source (Operator (Site L)) a k) (∑ i, D i)
      (budget (Fintype.card I) n M b q r η) := by
  intro K hK t ht f hf s
  let w := budget (Fintype.card I) n M b q r η (m:=m) (X:=Site L)
  have hz : ‖1-(t:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact sub_le_self _ ht.1
  have hf' : Fits (fun x => w x*t) f K := hf
  have hi (i : I) : ‖Flip.op (source (Operator (Site L)) a k) (D i) (1-(t:ℂ)) f s‖ ≤
      K*Real.exp (w s*t)*(‖D i s‖+3*toll M r*q) := by
    have hm' := scale_bound hr (hm i)
    refine ((hd i).row hr hw (hm'.trans hsc)
      (budget_source hq hβ hk ht) hf' hK hz s).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by norm_num)) hq)) (by positivity)
  rw [sum_op]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (add_le_add (sum_norm Y n hd hq hη h1 hb s) le_rfl).trans_eq
  unfold budget baseCost slope
  ring

end Cube
end Record
end Hubbard.Electron

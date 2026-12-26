module

public import Hubbard.Dilation
public import Hubbard.Motion

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace

namespace Hubbard.Flip
variable {S I : Type} [Fintype I] [CommMonoid S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def shift (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : S) :
    (S → E) →L[ℂ] (S → E) :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (r*s)

def source (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (a : I → ℝ) (k : I → S) :=
  ∑ i, ((a i:ℂ)*Complex.I) • shift E (k i)

theorem shift_apply (r : S) (f : S → E) (s : S) : shift E r f s = f (r*s) := rfl

theorem source_apply (a : I → ℝ) (k : I → S) (f : S → E) (s : S) :
    source E a k f s = ∑ i, ((a i:ℂ)*Complex.I) • f (k i*s) := by
  simp only [source,sum_apply,Finset.sum_apply,
    smul_apply,Pi.smul_apply,shift_apply]

theorem shifts (r s : S) : Commute (shift E r) (shift E s) := by
  apply ContinuousLinearMap.ext
  intro f
  funext b
  simp only [mul_apply_eq_comp,shift_apply,mul_left_comm]

theorem sources {J : Type} [Fintype J] (a : I → ℝ) (k : I → S) (b : J → ℝ) (l : J → S) :
    Commute (source E a k) (source E b l) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((shifts _ _).smul_left _).smul_right _

def character (χ : S → ℝ) (v : E) : S → E := fun s => (χ s:ℂ) • v

theorem mode (a : I → ℝ) (k : I → S) (χ : S → ℝ) (v : E) (hc : ∀ r s, χ (r*s) = χ r*χ s) :
    source E a k (character χ v) = (((∑ i, a i*χ (k i):ℝ):ℂ)*Complex.I) • character χ v := by
  funext s
  rw [source_apply,Pi.smul_apply,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [character,hc,Complex.ofReal_mul,smul_smul]
  congr 1
  ring

theorem eig_exp [CompleteSpace E] {A : E →L[ℂ] E} {v : E} {z : ℂ} (h : A v = z • v) :
    exp A v = Complex.exp z • v := by
  have hp (n : ℕ) : (A^n) v = z^n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_apply_eq_comp,h,map_smul,ih,smul_smul,pow_succ']
  have hh := (expSeries_hasSum_exp (𝕂:=ℂ) A).mapL (ContinuousLinearMap.apply ℂ E v)
  have he := (expSeries_hasSum_exp (𝕂:=ℂ) z).smul_const v
  simp only [expSeries_apply_eq,ContinuousLinearMap.apply_apply,smul_apply,hp,
    smul_eq_mul,smul_smul] at hh he
  rw [Complex.exp_eq_exp_ℂ]
  exact hh.unique he

end Hubbard.Flip

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

open Flip
namespace Cube
variable {m n : ℕ} {I : Type} [Fintype I]

abbrev Signs (X : Type) (m : ℕ) := Fin m → X × Bool → ℤˣ

def schedule (s : Signs X m) : Schedule X m := fun l p => ((s l p : ℤ):ℝ)

omit [Fintype X] in
theorem schedule_mul (s r : Signs X m) : schedule (s*r) = schedule s * schedule r := by
  funext l p
  simp [schedule]

omit [Fintype X] in
theorem schedule_one : schedule (1 : Signs X m) = 1 := by
  funext l p
  simp [schedule]

omit [Fintype X] in
theorem schedule_abs (s : Signs X m) (l : Fin m) (p : X × Bool) : |schedule s l p| = 1 := by
  rcases Int.units_eq_one_or (s l p) with h|h <;> simp [schedule,h]

def word (f : Histories X m n) (s : Signs X m) := profile (schedule s) f

omit [Fintype X] in
theorem word_mul (f : Histories X m n) (s r : Signs X m) : word f (s*r) = word f s * word f r := by
  rw [word,schedule_mul,profile_mul]; rfl

omit [Fintype X] in
theorem word_abs (f : Histories X m n) (s : Signs X m) : |word f s| = 1 := by
  have h (l : Fin m) (q : Mark X) : |emission (schedule s l) q| = 1 := by
    cases q with
    | none => exact abs_one
    | some p => exact schedule_abs s _ _
  simp [word,profile,factor,Finset.abs_prod,h]

def lift (b : Schedule X m) : Signs X m := fun l p => if b l p = 1 then 1 else -1

omit [Fintype X] in
theorem schedule_lift {b : Schedule X m} (h : ∀ l p, |b l p| = 1) : schedule (lift b) = b := by
  funext l p
  rcases eq_or_eq_neg_of_abs_eq (by rw [h l p,abs_one] : |b l p| = |(1:ℝ)|) with hh|hh <;>
    norm_num [schedule,lift,hh]

omit [Fintype X] in
theorem lift_test {F : Test X m} {Ω : Set X} (h : F.Local Ω) (i : F.I) :
    schedule (lift (F.mask i)) = F.mask i := schedule_lift (fun l p => (h i l p).1)

variable (a : I → ℝ) (k : I → Signs X m)

def phase (f : Histories X m n) :=
  Complex.exp (((∑ i, a i * word f (k i):ℝ):ℂ) * Complex.I)

omit [Fintype X] in
theorem norm_phase (f : Histories X m n) : ‖phase a k f‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem read_paths (T : Histories X m n → Op X) (s : Signs X m) :
    exp (source (Operator X) a k) (fun r => paths T (fun f => word f r)) s =
      paths T (fun f => phase a k f * word f s) := by
  have hp : (fun r => paths T (fun f => word f r)) =
      ∑ f, character (word f) (cp (T f)) := by
    ext r : 1
    rw [Finset.sum_apply]
    rfl
  rw [hp,map_sum,Finset.sum_apply,paths]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [eig_exp (mode a k _ _ (word_mul f)),Pi.smul_apply,character,phase,smul_smul]

variable (G : Lattice X) (t u e τ : ℝ)

def table (s : Signs X m) := action G t u e (schedule s) τ

theorem first (m : ℕ) : table G t u e τ (1 : Signs X m) = Flow.U (-generator G t u e) (m*τ) := by
  rw [table,schedule_one,action_one]

/-- Initial estimate for interpolation, with any number of overlapping
tests. Only the coefficients being real and the masks being signs matter. -/
theorem contraction (hu : 0 ≤ u) (ht : 0 ≤ τ) (hg : (generator G t u e).PosSemidef)
    (s : Signs X m) :
    ‖exp (source (Operator X) a k) (table G t u e τ) s‖ ≤ 1 := by
  let T (n : ℕ) := plan G t u e m n τ
  let B (n : ℕ) (r : Signs X m) := paths (T n) (fun f => word f r)
  have hh : Tendsto B atTop (𝓝 (table G t u e τ)) :=
    tendsto_pi_nhds.mpr fun r => schedule_limit G t u e hu ht (schedule r)
  have ho := tendsto_pi_nhds.mp (((exp (source (Operator X) a k)).continuous.tendsto _).comp hh) s
  have hn := (plan_limit G t u e hu ht m).norm
  refine (le_of_tendsto_of_tendsto ho.norm hn (Eventually.of_forall ?_)).trans
    (contraction_time hg (by positivity))
  intro n
  change ‖exp (source (Operator X) a k) (B n) s‖ ≤ ‖plain (T n)‖
  unfold B
  rw [read_paths]
  refine phase_contraction _ fun f => ?_
  rw [norm_mul,norm_phase,Complex.norm_real,Real.norm_eq_abs,word_abs,one_mul]

end Cube
end Record
end Hubbard.Electron

module

public import Hubbard.Ensemble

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

namespace Signal
open Flip
variable {S : Type} [CommMonoid S] {A D : S → Operator X} {I : Type} [Fintype I]

abbrev Marking (X : Type) (S : Type) [CommMonoid S] := X × Bool → Tone S

def extend (w : Marking X S) : Mark X → Tone S
  | none => neutral S
  | some p => w p

abbrev Field (X : Type) := X × Bool → ℂ

def field (w : Marking X S) (s : S) : Field X := fun p => (w p).val s

def addField (b : Field X) : Operator X :=
  ∑ p : X × Bool, (b p-1) • cp (pin p.1 p.2)

variable (G : Lattice X) (t u e : ℝ)

def tilt (b : Field X) := -generator G t u e + ((u:ℂ)/2) • addField b

def gate (w : Marking X S) (τ : ℝ) (s : S) :=
  Flow.U (tilt G t u e (field w s)) τ

theorem tilt_one : tilt G t u e 1 = -generator G t u e := by simp [tilt,addField]

theorem gate_first (w : Marking X S) (τ : ℝ) :
    gate G t u e w τ 1 = Flow.U (-generator G t u e) τ := by
  rw [gate,show field w 1 = 1 by ext; simp [field],tilt_one]

theorem tilt_real (b : Mask X) :
    tilt G t u e (fun p => (b p:ℂ)) = drive G t u e b := rfl

theorem beam_step {h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (w : Marking X S) (s : S) :
    beam (step G t u e h) (extend w) s =
      1 + h • tilt G t u e (field w s) + (h*h) • cp (idle G t u e) := by
  have hp : beam (step G t u e h) (extend w) s - plain (step G t u e h) =
      (h:ℂ) • ((u:ℂ)/2) • addField (field w s) := by
    simp only [beam,paths,plain_eq,Fintype.sum_option,extend,neutral,MonoidHom.one_apply,
      one_smul,add_sub_add_left_eq_sub,step,cp_scaled _ _ (by positivity : 0 ≤ h*u/2),
      addField,Finset.smul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [field,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    module
  rw [sub_eq_iff_eq_add.mp hp,plain_step G t u e hu hh,approx,tilt,smul_add,Complex.coe_smul]
  abel

theorem gate_ensemble {τ : ℝ} (hu : 0 ≤ u) (hτ : 0 ≤ τ) (w : Marking X S) :
    Ensemble (gate G t u e w τ) := by
  let f (n : ℕ) := beam (step G t u e (τ*(n:ℝ)⁻¹)) (extend w) ^ n
  have hf (n : ℕ) : Ensemble (f n) :=
    (Simple.ensemble (show Simple (beam (step G t u e (τ*(n:ℝ)⁻¹)) (extend w)) from
      ⟨Mark X,inferInstance,_,_,rfl⟩)).pow n
  apply Ensemble.limit (l:=atTop) (Eventually.of_forall hf)
  refine tendsto_pi_nhds.mpr fun s => ?_
  let m (h : ℝ) := 1 + (τ*h) • tilt G t u e (field w s) +
    ((τ*h)*(τ*h)) • cp (idle G t u e)
  have hd := (hasDerivAt_id' (0:ℝ)).const_mul τ
  have he : HasDerivAt m (τ • tilt G t u e (field w s)) 0 := by
    simpa [m,Pi.add_def] using!
      (((hd.smul_const (tilt G t u e (field w s))).const_add 1).add
        ((hd.mul hd).smul_const (cp (idle G t u e))))
  apply (ProductLimit.product he (by simp [m])).congr
  intro n
  simp only [f,Pi.pow_apply,beam_step G t u e hu (by positivity : 0 ≤ τ*(n:ℝ)⁻¹),m]


abbrev Frame (X : Type) (S : Type) [CommMonoid S] := {x : ℝ // 0 ≤ x} × Marking X S

def length (w : List (Frame X S)) : ℝ :=
  (w.map (fun i => i.1.val)).sum

def run (w : List (Frame X S)) : S → Operator X :=
  (w.map (fun i => gate G t u e i.2 i.1.val)).prod

omit [Fintype X] in
theorem length_nonneg (w : List (Frame X S)) : 0 ≤ length w := by
  induction w with
  | nil => simp [length]
  | cons a w ih => simpa [length] using add_nonneg a.1.2 ih

theorem run_ensemble (hu : 0 ≤ u) (w : List (Frame X S)) : Ensemble (run G t u e w) := by
  induction w with
  | nil => simpa [run] using (Ensemble.one (S:=S) (X:=X))
  | cons a w ih => exact (gate_ensemble G t u e hu a.1.2 a.2).mul ih

theorem run_first (w : List (Frame X S)) :
    run G t u e w 1 = Flow.U (-generator G t u e) (length w) := by
  induction w with
  | nil => simp [run,length,Flow.zero]
  | cons a w ih =>
    change gate G t u e a.2 a.1 1 * run G t u e w 1 = _
    rw [gate_first,ih,show length (a::w) = a.1.val + length w by simp [length]]
    let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
    unfold Flow.U
    rw [add_smul,exp_add_of_commute]
    exact ((Commute.refl _).smul_left _).smul_right _

theorem run_contract [Fintype S] (hu : 0 ≤ u) (hg : (generator G t u e).PosSemidef)
    {P : (S → Operator X) →L[ℂ] (S → Operator X)} (hp : RealPhase P)
    (w : List (Frame X S)) (s : S) :
    ‖Motion.U P 1 (run G t u e w) s‖ ≤ 1 := by
  rw [Motion.U,one_smul]
  apply ((run_ensemble G t u e hu w).contract hp s).trans
  rw [run_first]
  exact contraction_time hg (length_nonneg _)

end Signal
end Record
end Hubbard.Electron

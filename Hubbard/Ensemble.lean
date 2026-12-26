module

public import Hubbard.Cube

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

structure Tone (S : Type) [CommMonoid S] where
  val : S →* ℂ
  unit : ∀ s, ‖val s‖ = 1

def Tone.mul (χ ρ : Tone S) : Tone S :=
  ⟨χ.val*ρ.val,fun s => by rw [MonoidHom.mul_apply,norm_mul,χ.unit,ρ.unit,mul_one]⟩

def neutral (S : Type) [CommMonoid S] : Tone S := ⟨1,by simp⟩

def beam (T : I → Op X) (χ : I → Tone S) (s : S) : Operator X :=
  paths T fun i => (χ i).val s

def Simple (A : S → Operator X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (T : I → Op X) (χ : I → Tone S), A = beam T χ

def Ensemble (A : S → Operator X) : Prop := A ∈ closure {B : S → Operator X | Simple B}

omit [Fintype X] in
theorem beam_first (T : I → Op X) (χ : I → Tone S) : beam T χ 1 = plain T := by
  simp [beam,plain]

theorem Simple.one : Simple (1 : S → Operator X) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => neutral S,?_⟩
  funext s
  simp [beam,paths,neutral,cp_one]

theorem Simple.mul (h : Simple A) (g : Simple D) : Simple (A*D) := by
  obtain ⟨I,hI,T,χ,rfl⟩ := h
  obtain ⟨J,hJ,V,ρ,rfl⟩ := g
  refine ⟨I × J,inferInstance,fun ij => T ij.1 * V ij.2,fun ij => (χ ij.1).mul (ρ ij.2),?_⟩
  funext s
  simp only [Pi.mul_apply,beam,paths,Finset.sum_mul,Fintype.sum_prod_type,
    Finset.mul_sum,Tone.mul,MonoidHom.mul_apply,cp_mul,smul_mul_assoc,mul_smul_comm]
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]

omit [Fintype X] in
theorem Simple.ensemble (h : Simple A) : Ensemble A := subset_closure h

theorem Ensemble.mul (h : Ensemble A) (g : Ensemble D) : Ensemble (A*D) := by
  have hc : IsClosed {B : S → Operator X | Ensemble B} := isClosed_closure
  have hd : {Y : S → Operator X | Simple Y} ⊆
      (fun Y => Y*D) ⁻¹' {B | Ensemble B} := by
    intro Y hY
    exact closure_minimal (t:=(fun W => Y*W) ⁻¹' {B | Ensemble B})
      (fun Z hz => (Simple.mul hY hz).ensemble)
      (hc.preimage (continuous_const.mul continuous_id)) g
  exact closure_minimal hd (hc.preimage (continuous_id.mul continuous_const)) h


theorem Ensemble.one : Ensemble (1 : S → Operator X) := Simple.one.ensemble

theorem Ensemble.pow (h : Ensemble A) (n : ℕ) : Ensemble (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

omit [Fintype X] in
theorem Ensemble.limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → S → Operator X}
    (hf : ∀ᶠ i in l, Ensemble (f i)) (h : Tendsto f l (𝓝 A)) : Ensemble A :=
  isClosed_closure.mem_of_tendsto h hf

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

def vector (χ : Tone S) (v : B) (s : S) := χ.val s • v

def RealPhase (P : (S → B) →L[ℂ] (S → B)) : Prop :=
  ∀ (χ : Tone S), ∃ a : ℝ, ∀ v : B, P (vector χ v) = ((a:ℂ)*Complex.I) • vector χ v

theorem RealPhase.sum {P : I → (S → B) →L[ℂ] (S → B)} (h : ∀ i, RealPhase (P i)) :
    RealPhase (∑ i, P i) := by
  intro χ
  choose a ha using (fun i => h i χ)
  refine ⟨∑ i, a i,fun v => ?_⟩
  rw [sum_apply,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => ha i v

variable [Fintype S] {P : (S → Operator X) →L[ℂ] (S → Operator X)}

theorem Simple.contract (h : Simple A) (hp : RealPhase P) (s : S) :
    ‖exp P A s‖ ≤ ‖A 1‖ := by
  obtain ⟨I,hI,T,χ,rfl⟩ := h
  choose a ha using fun i => hp (χ i)
  have he : beam T χ = ∑ i, vector (χ i) (cp (T i)) := by
    funext r
    rw [Finset.sum_apply]
    rfl
  rw [beam_first,he,map_sum,Finset.sum_apply]
  let w (i : I) := Complex.exp ((a i:ℂ)*Complex.I) * (χ i).val s
  have hw (i : I) : ‖w i‖ ≤ 1 := by
    simp [w,(χ i).unit,Complex.norm_exp_ofReal_mul_I]
  refine le_trans (le_of_eq (congrArg norm ?_)) (phase_contraction T hw)
  apply Finset.sum_congr rfl
  intro i _
  rw [eig_exp (ha i _),Pi.smul_apply,vector,smul_smul]

theorem Ensemble.contract (h : Ensemble A) (hp : RealPhase P) (s : S) :
    ‖exp P A s‖ ≤ ‖A 1‖ :=
  closure_minimal (t:={Y : S → Operator X | ‖exp P Y s‖ ≤ ‖Y 1‖})
    (fun _ hY => Simple.contract hY hp s)
    (isClosed_le ((continuous_apply s).comp (exp P).continuous).norm (continuous_apply _).norm) h

end Signal
end Record
end Hubbard.Electron

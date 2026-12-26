module

public import Hubbard.RealStructure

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
open Pieces Script Motion
variable {D J : Type} {L : ℕ} {he : Even (L+3)}
    {t u e T r b c : ℝ} {w : Script D}
    {P Q : Operator (Site L)} {Y : Finset (Site L)}

theorem Stable.mono (h : Stable he Y t u e T r P) (hg : r ≤ b) :
    Stable he Y t u e T b P := fun F d => (h F d).mono hg

theorem Stable.smul (h : Stable he Y t u e T r P) (z : ℂ) :
    Stable he Y t u e T (‖z‖*r) (z • P) := fun F d => (h F d).smul z

theorem Stable.add (h : Stable he Y t u e T r P) (g : Stable he Y t u e T b Q) :
    Stable he Y t u e T (r+b) (P+Q) := fun F d => (h F d).add (g F d)

theorem Stable.mul (h : Stable he Y t u e T r P) (g : Stable he Y t u e T b Q)
    (hr : 0 ≤ r) : Stable he Y t u e T (r*b) (P*Q) := fun F d => (h F d).mul (g F d) hr

theorem Stable.zero : Stable he Y t u e T 0 0 := by
  intro S I _ _ _ F d
  have h : Mobile F he Y d t u e T 1 1 := Mobile.one
  simpa using h.smul 0

theorem Stable.sum [Fintype J] {f : J → Operator (Site L)} {B : J → ℝ}
    (hf : ∀ i, Stable he Y t u e T (B i) (f i)) :
    Stable he Y t u e T (∑ i, B i) (∑ i, f i) := by
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Stable.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact Stable.add (hf i) ih

theorem Stable.combine (h : Stable he Y t u e T r P) (g : Stable he Y t u e T r (cc P)) :
    Stable he Y t u e T (2*r) (pair P) := by
  intro S I _ _ _ F d
  simpa only [Complex.norm_I,one_mul,← two_mul,pair] using ((h F d).add (g F d)).smul Complex.I

structure Fits (he : Even (L+3)) (Y : Finset (Site L)) (t u e T : ℝ) (w : Script D)
    (P : Operator (Site L)) (B E : ℝ) (M : Program (Site L) D) : Prop where
  localTo : M.localTo Y
  unitary : M.unitary
  variation : M.variation ≤ B
  stable : Stable he Y t u e T B P
  stable_cc : Stable he Y t u e T B (cc P)
  cost : M.cost t u T w ≤ B
  error : ‖residual (squareBox he) t u e w M P‖ ≤ E

def Recovers (he : Even (L+3)) (Y : Finset (Site L)) (t u e T : ℝ) (w : Script D)
    (P : Operator (Site L)) (B E : ℝ) := ∃ M, Fits he Y t u e T w P B E M

variable {B E' : ℝ}

theorem Recovers.mono (h : Recovers he Y t u e T w P r b) (h1 : r ≤ B) (h2 : b ≤ E') :
    Recovers he Y t u e T w P B E' := by
  obtain ⟨M,hM⟩ := h
  exact ⟨M,hM.localTo,hM.unitary,hM.variation.trans h1,Stable.mono hM.stable h1,
    Stable.mono hM.stable_cc h1,hM.cost.trans h1,hM.error.trans h2⟩

theorem Recovers.plan (h : Recovers he Y t u e T w P B E')
    (hr : 2*B*Real.exp 1 ≤ r) (hb : B < b) (hc : 2*E' < c) :
    ∃ M, Plan he Y t u e T r b c w (pair P) M := by
  obtain ⟨M,hM⟩ := h
  have hp : 0 ≤ B := (Finset.sum_nonneg fun i _ => norm_nonneg (M.coeff i)).trans hM.variation
  have hg := (Real.exp_le_exp.mpr (by norm_num : (0:ℝ) ≤ 1))
  rw [Real.exp_zero] at hg
  refine ⟨M,hM.localTo,hM.unitary,?_,Stable.mono (Stable.combine hM.stable hM.stable_cc) ?_,
    hM.cost.trans_lt hb,(err_le ..).trans_lt ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hM.variation]) (Real.exp_pos _).le).trans hr
  · exact (le_mul_of_one_le_right (by positivity) hg).trans hr
  linarith only [hM.error,hc]



namespace Program
variable [Fintype J] (z : J → ℂ) (F : J → Program X D)

def join : Program X D where
  I := Σ j, (F j).I
  fin := inferInstance
  coeff := fun i => z i.1*(F i.1).coeff i.2
  input := fun i => (F i.1).input i.2

omit [Fintype X] in
theorem variation_join : (join z F).variation = ∑ i, ‖z i‖*(F i).variation := by
  simp only [join,variation,norm_mul,Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  rfl

theorem cost_join :
    (join z F).cost t u T w = ∑ i, ‖z i‖*(F i).cost t u T w := by
  simp only [join,cost,norm_mul,Finset.mul_sum]
  rw [← Fintype.sum_sigma']
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem output_join (G : Lattice X) :
    (join z F).output G t u e w = ∑ i, z i • (F i).output G t u e w := by
  simp only [join,output,mul_smul,Finset.smul_sum]
  rw [← Fintype.sum_sigma']
  rfl

theorem residual_join (G : Lattice X) (g : J → Operator X) :
    residual G t u e w (join z F) (∑ i, z i • g i) =
      ∑ i, z i • residual G t u e w (F i) (g i) := by
  simp only [residual,output_join,transport,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,smul_sub,Finset.sum_sub_distrib]

end Program

theorem Recovers.join [Fintype J] (z : J → ℂ)
    {g : J → Operator (Site L)} {A E : J → ℝ}
    (h : ∀ i, Recovers he Y t u e T w (g i) (A i) (E i)) :
    Recovers he Y t u e T w (∑ i, z i • g i) (∑ i, ‖z i‖*A i) (∑ i, ‖z i‖*E i) := by
  unfold Recovers at h
  choose F hF using h
  refine ⟨Program.join z F,fun i => (hF i.1).localTo i.2,fun i => (hF i.1).unitary i.2,?_,
    Stable.sum (fun i => Stable.smul (hF i).stable (z i)),?_,?_,?_⟩
  · rw [Program.variation_join]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hF i).variation (norm_nonneg _)
  · simp only [map_sum,cc_smul]
    intro S I _ _ _ G d
    simpa only [RCLike.norm_conj] using
      (Stable.sum (fun i => Stable.smul (hF i).stable_cc (conj (z i))) G d)
  · rw [Program.cost_join]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hF i).cost (norm_nonneg _)
  rw [Program.residual_join]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hF i).error (norm_nonneg _)


end Signal
end Record
end Hubbard.Electron

module

public import Hubbard.CurrentForm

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

/-- An attainable insertion in a cell with two equal halves. The second
bound includes the transport needed for the row at the identity. -/
def Attain (G : Lattice X) (t u e τ : ℝ) (D : ℕ) (Ω : Set X) (P : Operator X)
    (v ε : ℝ) : Prop :=
  ∃ (F : Test X (2*D)) (Q : Operator X), F.Local Ω ∧
    ‖P‖ + F.variation ≤ v ∧
    F.output G t u e τ = Test.frame (-generator G t u e) (D*τ) Q ∧
    ‖Motion.transport (-generator G t u e) (↑(D*τ:ℝ)) (P-Q)‖ ≤ ε

namespace Attain
variable {G : Lattice X} {t u e τ v ε : ℝ} {D : ℕ} {Ω : Set X} {P : Operator X}

theorem test (h : Attain G t u e τ D Ω P v ε) :
    ∃ F : Test X (2*D), F.Local Ω ∧ ‖P‖+F.variation ≤ v ∧
      ‖error G t u e τ D P F 1‖ ≤ ε := by
  obtain ⟨F,Q,hf,hv,ho,ha⟩ := h
  exact ⟨F,hf,hv,by rw [error_transport _ _ _ _ _ _ rfl hf ho]; exact ha⟩

theorem weaken (h : Attain G t u e τ D Ω P v ε) {v' ε' : ℝ} (hv' : v ≤ v') (he' : ε ≤ ε') :
    Attain G t u e τ D Ω P v' ε' := by
  obtain ⟨F,Q,hf,hv,ho,ha⟩ := h
  exact ⟨F,Q,hf,hv.trans hv',ho,ha.trans he'⟩

theorem mix {Z : I → Operator X} {w δ : I → ℝ}
    (h : ∀ i, Attain G t u e τ D Ω (Z i) (w i) (δ i)) (a : I → ℝ) :
    Attain G t u e τ D Ω (∑ i, (a i:ℂ) • Z i)
      (∑ i, |a i| * w i) (∑ i, |a i| * δ i) := by
  choose F Q hf hv ho he using h
  refine ⟨Test.blend a F,∑ i, (a i:ℂ) • Q i,fun i => hf i.1 i.2,?_,?_,?_⟩
  · rw [Test.var_blend]
    apply (add_le_add (norm_sum_le ..) le_rfl).trans
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,← mul_add]
    exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
  · rw [Test.out_blend]
    simp only [ho,Test.frame,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  rw [← Finset.sum_sub_distrib,Motion.transport,Finset.mul_sum,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← smul_sub,mul_smul_comm,smul_mul_assoc,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

end Attain

open Current
variable {L : ℕ} (he : Even (L+3)) (t u e : ℝ)
  {N k H n : ℕ} {c r d τ : ℝ}

theorem padded {P : Operator (Site L)} {Ω : Set (Site L)}
    (hu : 0 < u) (hp : Cost (generators (squareBox he) t u e) Ω P N k c) (hN : N ≤ H)
    (hr : 0 < r) (hk : 4*H*r*Support.rate t u ≤ 1/2) (hc : 4*|u| * r ≤ 1/2)
    (hτ : 0 < τ) (hd : τ < d) (hn : (n:ℝ)*d < r) :
    Attain (squareBox he) t u e τ (H*n) Ω P (‖P‖+expense N k n u τ c)
      (precision N k n u τ c r d) := by
  let s : ℝ := ((H*n:ℕ):ℝ)*τ
  have hs : (‖(s:ℂ)‖+3*N*r)*Support.rate t u ≤ 1/2 := by
    apply le_trans _ hk
    apply mul_le_mul_of_nonneg_right _ (Support.rate_nonneg t u)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ s by unfold s; positivity)]
    unfold s
    rw [Nat.cast_mul]
    have he' : (n:ℝ)*τ ≤ r :=
      (mul_le_mul_of_nonneg_left hd.le (Nat.cast_nonneg n)).trans hn.le
    have hn' : (N:ℝ) ≤ H := by exact_mod_cast hN
    nlinarith only [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg H),
      mul_le_mul_of_nonneg_right hn' hr.le]
  obtain ⟨F,Q,hf,hv,ho,ha⟩ := Test.transport_quantify he t u e hu hp hr hs hc hτ hd hn
  let l := H*n - N*n
  have hl : l+N*n = H*n := Nat.sub_add_cancel (Nat.mul_le_mul_right _ hN)
  have ht : l+2*N*n+l = 2*(H*n) := by rw [Nat.mul_assoc]; omega
  refine ⟨Test.shift ht (F.pad l),Q,(hf.pad l).shift ht,?_,?_,ha⟩
  · rw [Test.var_shift,Test.var_pad]
    exact add_le_add le_rfl hv
  rw [Test.out_shift,Test.out_pad,ho]
  let A := -generator (squareBox he) t u e
  change Test.frame A _ (Test.frame A _ Q) = Test.frame A _ Q
  rw [Test.frame_add,← add_mul,← Nat.cast_mul,← Nat.cast_add,hl]

end Cube
end Record
end Hubbard.Electron

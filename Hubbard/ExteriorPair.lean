module

public import Hubbard.ExteriorOpen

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
namespace Branch
variable {I : Type} [Fintype I] {M : Submonoid (I → ℂ)} {a b : ℝ}
    {F G : I → Operator X}

open Charge Charge.Mask Signal
variable {Λ : Lattice X} {A B : Operator X} {i j : X} {Y : Finset X} {d : ℕ}
open Exchange
variable {o : Ordering X} {P : Operator X}
variable {Z : Finset X}
open Support
variable {r e t u : ℝ}
variable {H Q : Operator X}
variable {p q w : Stamp} {L R : Sheet I X}
variable {C : ℝ} {z : I → ℂ}
local notation "Γ" => globalSign X
variable {U V : I × Face → Operator X} {x : ℂ} {N : ℝ}
    {ℓ : Operator X →L[ℝ] ℝ}
namespace Exterior
variable {D : Exterior Λ H Y I}
open Set
variable {l m : ℝ → Sheet I X} {A₀ A₁ : Operator X}
    {g : ℝ → Operator X} {s : ℝ}
variable {T : ℝ} {W : Operator X →L[ℝ] ℝ}

def pair (D : Exterior Λ H Y I) (x : ℂ) (U J V : I × Face → Operator X) :
    Operator X →L[ℝ] Operator X →L[ℝ] ℝ :=
  let left := (ContinuousLinearMap.mulLeftRight ℝ _ U J).comp (insertMap I X)
  let right := ((ContinuousLinearMap.mul ℝ _).flip V).comp (insertMap I X)
  let f : Operator X →L[ℝ] Operator X →L[ℝ] (I × Face → Operator X) :=
    (ContinuousLinearMap.mul ℝ _).bilinearComp left right
  (ContinuousLinearMap.compL ℝ _ _ _ (view D.z x D.size D.ℓ)).comp f

theorem pair_apply (D : Exterior Λ H Y I) (x : ℂ) (U J V : I × Face → Operator X)
    (A B : Operator X) :
    D.pair x U J V A B =
    view D.z x D.size D.ℓ (U * insertAt I A * J * (insertAt I B * V)) := rfl

theorem pair_first (D : Exterior Λ H Y I) (x : ℂ) (U J V : I × Face → Operator X)
    (B : Operator X) :
    (D.pair x U J V).flip B = D.eval x U (J * (insertAt I B * V)) := by
  ext1 A
  rw [ContinuousLinearMap.flip_apply,pair_apply,eval,observe_apply,mul_assoc (U * _)]

theorem pair_second (D : Exterior Λ H Y I) (x : ℂ) (U J V : I × Face → Operator X)
    (A : Operator X) :
    D.pair x U J V A = D.eval x (U * insertAt I A * J) V := by
  ext1 B
  rw [pair_apply,eval,observe_apply,mul_assoc _ (insertAt I B)]

def separateAt (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (q : Stamp) (L : Sheet I X) (l m : ℝ → Sheet I X) (s : ℝ) :=
  if q.1-s = q.1 then D.pair x (U * developed L 0) 1 V
  else D.pair x (U * developed (l (q.1-s)) 0) (developed (m (q.1-s)) 0) V

theorem separateAt_flip (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (q : Stamp) (L : Sheet I X) (l m : ℝ → Sheet I X) (s : ℝ) (B : Operator X) :
    (D.separateAt x U V q L l m s).flip B =
      D.reverseAt x U (insertAt I B * V) q L l m 0 0 (q.1-s) := by
  unfold separateAt reverseAt
  split <;> simp only [pair_first,one_mul,along]

theorem separateAt_start (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (q : Stamp) (L : Sheet I X) (l m : ℝ → Sheet I X) (A B : Operator X) :
    D.separateAt x U V q L l m 0 A B = D.eval x (U * developed L 0) V (A*B) := by
  rw [← ContinuousLinearMap.flip_apply,separateAt_flip,sub_zero,right_value,eval,eval,
    move_right]

theorem Cut.trailing (h : Cut D p q L l m) (hs : q.1-s ∈ Icc p.1 q.1) :
    ∃ (a : Stamp) (J N : Sheet I X), a.1 = q.1-s ∧ D.Free p a J ∧ D.Free a q N ∧ L=J*N ∧
    (∀ x U V A₀ A₁, D.reverseAt x U V q L l m A₀ A₁ (q.1-s) =
      D.eval x (U * developed J A₀) (developed N A₁ * V)) ∧
    (∀ x U V, D.separateAt x U V q L l m s =
      D.pair x (U * developed J 0) (developed N 0) V) := by
  obtain ⟨a,ha,hj,hn,he⟩ := h.split _ hs
  by_cases hz : q.1-s=q.1
  · have hf : D.Free p q L := by rw [he];exact hj.join hn
    refine ⟨q,L,1,hz.symm,hf,.id,(mul_one L).symm,?_,?_⟩
    · simp only [reverseAt,hz,ite_true,developed_one,one_mul,implies_true]
    · simp only [separateAt,hz,ite_true,developed_one,implies_true]
  exact ⟨a,_,_,ha,hj,hn,he,by simp only [reverseAt,ite_eq_right hz,along,implies_true],
    by simp only [separateAt,ite_eq_right hz,implies_true]⟩

theorem Cut.trailing_ready (h : Cut D p q L l m) (ht : T+s ≤ q.1-p.1) (hs : 0 ≤ s)
    (hT : 0 ≤ T) (hu : D.Piece D.p p U) (hv : D.Piece q D.q V)
    (hb : Admissible (spinOrder X) Y B) (hx : ‖x‖ ≤ 1) (hh : Hᴴ = H) :
    Ready Λ H Y T (retro (D.reverseAt x U V q L l m 0 B (q.1-s))) := by
  obtain ⟨a,J,N,ha,hj,hn,_,he,_⟩ := h.trailing (s:=s) ⟨by linarith,by linarith⟩
  obtain ⟨l',m',hc⟩ := free_cut hj
  rw [he]
  exact hc.ready_left (by linarith) hu ((piece (develop hn hb)).join hv) hx hh

theorem Cut.trailing_bound (h : Cut D p q L l m) (hs : q.1-s ∈ Icc p.1 q.1)
    (hu : D.Piece D.p p U) (hv : D.Piece q D.q V)
    (hb : Admissible (spinOrder X) Y B) (hx : ‖x‖ ≤ 1)
    (ha : Charge.Circuit (spinOrder X) Λ Y d A) :
    ‖D.reverseAt x U V q L l m 0 B (q.1-s) A‖ ≤ 1 := by
  rw [h.back_eq _ _ _ _ _ _ (Near.circuit ha)]
  exact h.unit hs hu hv (no_penalty ..) hb hx ha.spend

end Exterior

end Branch
end Record
end Hubbard.Electron

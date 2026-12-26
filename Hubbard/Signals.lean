module

public import Hubbard.Marking
public import Hubbard.Waves
public import Hubbard.Pressure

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
variable {S : Type} [CommGroup S] {I : Type} [Fintype I]
  {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

structure Bank (S : Type) where
  I : Type
  fin : Fintype I
  a : I → ℂ
  k : I → S

attribute [instance] Bank.fin

namespace Bank
variable {J : Type} [Fintype J] (F : J → Bank S)

def normCost (X : Bank S) : ℝ := 2 * (∑ i, ‖X.a i‖) * Real.exp 1

def op (B : Type) [NormedRing B] [NormedAlgebra ℂ B] (X : Bank S) :=
  signal B X.a X.k

def Separate (p : J → S → Prop) : Prop :=
  ∀ i j, i ≠ j → ∀ l : (F i).I, ∀ s, p j ((F i).k l * s) ↔ p j s

variable {F} {p : J → S → Prop} {r b : ℝ}

omit [Fintype J] in
theorem Separate.inv (h : Separate F p) {i j : J} (hij : i ≠ j)
    (l : (F i).I) (s : S) : p j (((F i).k l)⁻¹ * s) ↔ p j s := by
  simpa using (h i j hij l (((F i).k l)⁻¹*s)).symm

omit [Fintype J] in
theorem Separate.leaves (h : Separate F p) {i j : J} (hij : i ≠ j) :
    Flip.leaves (op B (F i)) (keep B (p j)) :=
  signal_leaves _ _ fun l s => by simp only [keep,h i j hij l s]

theorem Separate.rate (h : Separate F p) (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (i : J) (hv : normCost (F i) ≤ r) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rate (fun s => tax p r b s*t) (op B (F i)) r := by
  have aux (k : S) (g : ∀ j, i ≠ j → ∀ s, p j (k*s) ↔ p j s) (s : S) :
      tax p r b (k*s)*t ≤ tax p r b s*t+1 := by
    have hh := tax_step (p:=p) (b:=b) (s:=s) (j:=i) hr hr' (fun y hy => g y (Ne.symm hy) s)
    have := mul_le_mul_of_nonneg_right hh ht.1
    linarith only [this,ht.2]
  exact (signal_rate _ _ (fun l => aux _ (fun j hij => h i j hij l))
    (fun l => aux _ (fun _ hij => h.inv hij l))).mono hv

variable [Fintype S] [CompleteSpace B] {A : S → B} {E : J → S → B} {C : J → B}
    {d : ℕ} {c : ℝ}

theorem estimate (hs : ∀ i, p i 1) (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ i j, Commute (C i) (C j)) (hsep : Separate F p)
    (hv : ∀ i, normCost (F i) ≤ r) (hu : ∀ j, ‖C j‖ ≤ r)
    (he : ∀ j s, p j s → A s*C j-op B (F j) A s = E j s*A s)
    (hD : ∀ j, Cost (fun i => op B (F i)) d (E j) b)
    (h1 : ∀ j, ‖E j 1‖ ≤ c)
    (h0 : ∀ s, ‖Motion.U (∑ i, op B (F i)) 1 A s‖ ≤ 1) :
    ‖A 1 * exp (∑ i, C i)‖ ≤ Real.exp (Fintype.card J * price d r b c) :=
  separated hs hr hr' hb hc (fun _ => signal_regular _ _)
    (fun _ _ => signal_commute _ _ _ _) hm (fun _ _ hij => hsep.leaves hij)
    (fun i => hsep.rate hr hr' i (hv i)) hu he hD h1 h0

end Bank


variable {J : Type} [Fintype J] [Fintype S]
    {F : J → Bank S} {p : J → S → Prop}
    {E : J → S → Operator X} {W : J → Operator X}
    {d : ℕ} {r b c : ℝ}

def chargeAt (H W : Operator X) := exp H * W * exp (-H)

theorem chargeAt_commute (H : Operator X) {A D : Operator X}
    (h : Commute A D) : Commute (chargeAt H A) (chargeAt H D) := by
  show chargeAt H A * chargeAt H D = chargeAt H D * chargeAt H A
  unfold chargeAt
  simp only [← mul_assoc]
  rw [mul_assoc (exp H*A) (exp (-H)),Pressure.cancel_neg,mul_one,
    mul_assoc (exp H*D) (exp (-H)),Pressure.cancel_neg,mul_one,mul_assoc (exp H) A,h.eq,
    mul_assoc (exp H) D]

variable (G : Lattice X) (t u e : ℝ) (w : List (Frame X S))

def half := (length w / 2) • generator G t u e

theorem order (hu : 0 ≤ u) (hg : (generator G t u e).PosSemidef)
    (hw : IsSelfAdjoint (∑ j, W j))
    (hs : ∀ i, p i 1) (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : ∀ i j, Commute (W i) (W j)) (hsep : Bank.Separate F p)
    (hv : ∀ i, Bank.normCost (F i) ≤ r)
    (hn : ∀ j, ‖chargeAt (half G t u e w) (W j)‖ ≤ r)
    (he : ∀ j s, p j s →
      run G t u e w s * chargeAt (half G t u e w) (W j) -
        Bank.op (Operator X) (F j) (run G t u e w) s = E j s * run G t u e w s)
    (hD : ∀ j, Cost (fun i => Bank.op (Operator X) (F i)) d (E j) b)
    (h1 : ∀ j, ‖E j 1‖ ≤ c) :
    ∑ j, W j ≤ (Fintype.card J * price d r b c) • (1 : Operator X) +
      length w • generator G t u e := by
  let H := half G t u e w
  have hH : IsSelfAdjoint H := IsSelfAdjoint.smul (IsSelfAdjoint.all _)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hg.isHermitian)
  have h2 : H+H = length w • generator G t u e := by
    unfold H half
    rw [← add_smul,add_halves]
  have hh := Bank.estimate (C:=fun i => chargeAt H (W i)) hs hr hr' hb hc
    (fun i j => chargeAt_commute H (hm i j)) hsep hv hn he hD h1
    (run_contract G t u e hu hg (RealPhase.sum (fun _ => signal_real _ _)) w)
  rw [run_first,Flow.U,smul_neg,← h2] at hh
  simp only [chargeAt,← Finset.sum_mul,← Finset.mul_sum] at hh
  have ho := Pressure.order hH hw hh
  rwa [h2,Algebra.algebraMap_eq_smul_one] at ho

end Signal
end Record
end Hubbard.Electron

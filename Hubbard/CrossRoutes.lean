module

public import Hubbard.StripRoute

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {f g : D → ℂ} {A B : ℝ}
variable {ι κ : Type} {S : Scope X D} {C : D → Prop}
  {i l : ι} {j k K : ℕ} {c ε ρ a u e : ℝ} {T : Finset ι}
variable [DecidableEq ι] [DecidableEq κ] {P : Panel ι D} {Q : Panel κ D} {b : κ}

def Cross (S : Scope X D) (C : D → Prop) (P : Panel ι D) (j : ℕ)
    (Q : Panel κ D) (k n : ℕ) : Prop :=
  ∃ i b l m, l ≤ n ∧ m ≤ n ∧ i ∈ P.L j ∧ b ∈ Q.L k ∧
    Route P S C j (P.tag j) i l ∧ Route Q S C k b (Q.tag k) m ∧ Link S C P i Q b

def toll (n : ℕ) (A B : ℝ) : ℝ := (2*n+1)*A*B

theorem Panel.Valid.cross (hp : P.Valid S C A) (hq : Q.Valid S C B)
    (hj : j < P.r) (hk : k < Q.r) (hc : Cross S C P j Q k n) :
    Span S C (fun t =>
      P.coeff j ∅ t * Q.point k t - P.point j t * Q.coeff k ∅ t) (toll n A B) := by
  obtain ⟨i,b,l,m,hl,hm,hi,hb,hr,hr',he⟩ := hc
  have hu := (hp.route hj hr).weight (hq.controls k hk ∅ (by simp))
  have hv := (hq.route hk hr').weight (hp.controls j hj ∅ (by simp))
  have hb' := hp.bridge hq hj hk hi hb he
  have hh := (hu.add hb').add hv
  have hA := hp.nn
  have hB := hq.nn
  have hle : l*A*B + A*B + m*B*A ≤ toll n A B := by
    calc
      _ = ((l:ℝ)+1+m)*A*B := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hB
        apply mul_le_mul_of_nonneg_right _ hA
        have h₁ : (l:ℝ) ≤ n := by exact_mod_cast hl
        have h₂ : (m:ℝ) ≤ n := by exact_mod_cast hm
        linarith
  convert hh.mono hle using 1
  funext t
  unfold point
  ring

def contrast (P : Panel ι D) (Q : Panel κ D) (t : D) :=
  (1-P.defect t) * Q.primitive t - P.primitive t * (1-Q.defect t)

theorem Panel.Valid.compare (hp : P.Valid S C A) (hq : Q.Valid S C B)
    (hc : ∀ j < P.r, ∀ k < Q.r, Cross S C P j Q k n) :
    Span S C (contrast P Q) (P.r * (Q.r * toll n A B)) := by
  have hh := Span.sum (range P.r) (A:=fun _ => ∑ _ ∈ range Q.r, toll n A B)
    (f:=fun j t => ∑ k ∈ range Q.r,
      (P.coeff j ∅ t * Q.point k t - P.point j t * Q.coeff k ∅ t)) fun j hj =>
    Span.sum (range Q.r) (A:=fun _ => toll n A B)
      (f:=fun k t => P.coeff j ∅ t * Q.point k t - P.point j t * Q.coeff k ∅ t)
      (fun k hk => hp.cross hq (mem_range.mp hj) (mem_range.mp hk)
        (hc j (mem_range.mp hj) k (mem_range.mp hk)))
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  convert hh using 1
  funext t
  simp only [contrast,primitive,sum_sub_distrib,← mul_sum,← sum_mul,sum_coeff]

theorem Panel.Valid.contrast_error (hp : P.Valid S C A) (hq : Q.Valid S C B)
    {t : D} (hc : C t) :
    ‖Q.primitive t - P.primitive t - contrast P Q t‖ ≤
      (1/2)^P.h * ‖Q.primitive t‖ + ‖P.primitive t‖ * (1/2)^Q.h := by
  rw [show Q.primitive t - P.primitive t - contrast P Q t =
    P.defect t * Q.primitive t - P.primitive t * Q.defect t by unfold contrast;ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hp.error t hc) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hq.error t hc) (norm_nonneg _))

end Hubbard.Trig

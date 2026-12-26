module

public import Hubbard.OnTurn

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {X D : Type} {f g : D → ℂ} {A B : ℝ}

/-- All phases and pair factors must use the same real axis for each angle.
The near relation may include equal sites when the resulting pair is zero. -/
structure Scope (X D : Type) where
  Y : Finset X
  b : ℝ
  σ : ℝ
  pos : 0 < σ
  axis : ℝ → D → X → ℝ
  wedge : X → X → D → ℂ
  near : X → X → Prop

def Scope.waves (S : Scope X D) (θ : ℝ) :=
  value (Y:=S.Y) (b:=S.b) (S.axis θ)

variable {S : Scope X D} {C C' : D → Prop}

theorem Scope.law (S : Scope X D) (θ : ℝ) :
    Law (S.waves θ) (price S.σ) := Trig.law S.pos.le _

def Coeff (S : Scope X D) (C : D → Prop) (f : D → ℂ) (A : ℝ) : Prop :=
  ∃ F : ℂ → D → ℂ, PositivePowers F ∧ F 0 = f ∧
    ∀ θ : ℝ, ∃ g : D → ℂ, Wiener (S.waves θ) (price S.σ) g A ∧
      ∀ t, C t → g t = F (turn θ) t

theorem Coeff.nonneg (h : Coeff S C f A) : 0 ≤ A := by
  obtain ⟨F,_,_,hθ⟩ := h
  obtain ⟨g,hg,_⟩ := hθ 0
  exact hg.nonneg (S.law 0)

theorem Coeff.const (S : Scope X D) (C : D → Prop) (a : ℂ) :
    Coeff S C (fun _ => a) ‖a‖ :=
  ⟨_,PositivePowers.const _,rfl,fun θ =>
    ⟨_,((S.law θ).const a).wiener,fun _ _ => rfl⟩⟩

theorem Coeff.mul (hf : Coeff S C f A) (hg : Coeff S C g B) :
    Coeff S C (fun t => f t * g t) (A*B) := by
  obtain ⟨F,hF,rfl,h⟩ := hf
  obtain ⟨G,hG,rfl,h'⟩ := hg
  refine ⟨_,hF.mul hG,rfl,fun θ => ?_⟩
  obtain ⟨u,hu,he⟩ := h θ
  obtain ⟨v,hv,hv'⟩ := h' θ
  exact ⟨_,hu.mul hv (S.law θ),fun t ht => by rw [he t ht,hv' t ht]⟩

theorem Coeff.restrict (hf : Coeff S C f A) (h : ∀ t, C' t → C t) : Coeff S C' f A := by
  obtain ⟨F,hF,rfl,h'⟩ := hf
  refine ⟨_,hF,rfl,fun θ => ?_⟩
  obtain ⟨u,hu,he⟩ := h' θ
  exact ⟨_,hu,fun t ht => he t (h t ht)⟩

inductive Span (S : Scope X D) (C : D → Prop) : (D → ℂ) → ℝ → Prop
  | zero : Span S C (fun _ => 0) 0
  | pair {i j : X} {f : D → ℂ} {A : ℝ} :
    S.near i j → Coeff S C f A → Span S C (fun t => S.wedge i j t * f t) A
  | add {f g : D → ℂ} {A B : ℝ} :
    Span S C f A → Span S C g B → Span S C (fun t => f t + g t) (A+B)
  | mono {f : D → ℂ} {A B : ℝ} : Span S C f A → A ≤ B → Span S C f B

theorem Span.nonneg (h : Span S C f A) : 0 ≤ A := by
  induction h with
  | zero => exact le_rfl
  | pair _ h => exact h.nonneg
  | add _ _ ha hb => exact add_nonneg ha hb
  | mono _ h ih => exact ih.trans h

theorem Span.weight (h : Span S C f A) (hg : Coeff S C g B) :
    Span S C (fun t => f t * g t) (A*B) := by
  induction h with
  | zero => simpa using (Span.zero (S:=S) (C:=C))
  | pair hij hc => simpa only [mul_assoc] using Span.pair hij (hc.mul hg)
  | add _ _ ha hb => simpa only [add_mul] using ha.add hb
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_right h hg.nonneg)

theorem Span.scale (h : Span S C f A) (c : ℂ) :
    Span S C (fun t => c * f t) (‖c‖*A) := by
  simpa only [mul_comm _ c,mul_comm _ ‖c‖] using h.weight (Coeff.const S C c)

theorem Span.sub (h : Span S C f A) (hg : Span S C g B) :
    Span S C (fun t => f t - g t) (A+B) := by
  simpa only [sub_eq_add_neg,neg_one_mul,norm_neg,norm_one,one_mul] using h.add (hg.scale (-1))

theorem Span.sum {J : Type} (s : Finset J) {f : J → D → ℂ} {A : J → ℝ}
    (h : ∀ i ∈ s, Span S C (f i) (A i)) :
    Span S C (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, A i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Span.zero (S:=S) (C:=C))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Hubbard.Trig

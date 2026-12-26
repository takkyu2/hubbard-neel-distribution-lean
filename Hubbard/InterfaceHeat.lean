module

public import Hubbard.TwoFaces
public import Hubbard.FieldDynamics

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

theorem merge_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} (h : t ≤ s → HasDerivAt f f' t)
    (k : s ≤ t → HasDerivAt g g' t)
    (he : t = s → f t = g t) (hd : t = s → f' = g') :
    HasDerivAt (fun u => if u ≤ s then f u else g u)
      (if t ≤ s then f' else g') t := by
  rcases lt_trichotomy t s with ht|ht|ht
  · rw [ite_eq_left ht.le]
    apply (h ht.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with u hu using ite_eq_left (le_of_lt hu)
  · subst s
    rw [ite_eq_left le_rfl]
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a:=t)]
    have hl := (h le_rfl).hasDerivWithinAt (s:=Iic t)
    have hr := (k le_rfl).hasDerivWithinAt (s:=Ici t)
    apply HasDerivWithinAt.union
    · exact hl.congr (fun u hu => ite_eq_left hu) (ite_eq_left le_rfl)
    · rw [hd rfl]
      refine hr.congr ?_ (by simp [he rfl])
      intro u hu
      rcases eq_or_lt_of_le (show t ≤ u from hu) with rfl|ht
      · simp [he rfl]
      exact ite_eq_right (not_le.mpr ht)
  · rw [ite_eq_right (not_le.mpr ht)]
    apply (k ht.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu using ite_eq_right (not_le.mpr hu)

theorem heat_past (H : Operator X) (a s : ℝ) :
    HasDerivAt (fun t => heat H (t-a)) (heat H (s-a) * (-H)) s := by
  simpa only [Function.comp_def,one_smul] using!
    (heat_deriv_r H (s-a)).scomp s ((hasDerivAt_id' s).sub_const a)

theorem heat_split (H : Operator X) (a b s : ℝ) :
    heat H (b-a) = heat H (s-a) * heat H (b-s) := by
  let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
  rw [heat,heat,heat,Flow.U,Flow.U,Flow.U,
    ← exp_add_of_commute (((Commute.refl (-H)).smul_left _).smul_right _),
    ← add_smul,show s-a+(b-s)=b-a by ring]

def transport (H A₀ A₁ A B : Operator X) :=
  B - bracket H A - A₀*A + A*A₁

theorem heat_transport (H J A₀ A₁ : Operator X) (a b : ℝ)
    (hg : HasDerivAt g B s) (hj : Commute J (g s)) :
    HasDerivAt (fun t => heat (H+J+A₀) (t-a) * g t * heat (H+J+A₁) (b-t))
      (heat (H+J+A₀) (s-a) * transport H A₀ A₁ (g s) B * heat (H+J+A₁) (b-s)) s := by
  have hh := ((heat_past (H+J+A₀) a s).mul hg).mul (heat_reduce_l (H+J+A₁) b s)
  refine hh.congr_deriv ?_
  simp only [Pi.mul_apply,transport,bracket,mul_assoc,add_mul,mul_add,mul_sub,sub_mul,neg_mul,
    mul_neg]
  rw [← mul_assoc J (g s),hj.eq]
  simp only [mul_assoc]
  abel

/-- A cut may be discontinuous as an operator pair at a jump. For local
tests, both its value and the differentiated value paste exactly. -/
structure Cut (D : Exterior Λ H Y I) (p q : Stamp) (L : Sheet I X)
    (l m : ℝ → Sheet I X) : Prop where
  split : ∀ s ∈ Icc p.1 q.1, ∃ w : Stamp, w.1 = s ∧ D.Free p w (l s) ∧
    D.Free w q (m s) ∧ L = l s * m s
  start : l p.1 = 1 ∧ m p.1 = L
  finish : ∀ i A₀ A₁ A, Near (spinOrder X) Y A →
    l q.1 i A₀ * A * m q.1 i A₁ = L i A₀ * A
  move : ∀ s ∈ Icc p.1 q.1, ∀ (i : I) (A₀ A₁ : Operator X) (g : ℝ → Operator X) (B : Operator X),
    HasDerivAt g B s → Near (spinOrder X) Y (g s) →
    Near (spinOrder X) Y (transport H A₀ A₁ (g s) B) →
    HasDerivAt (fun t => l t i A₀ * g t * m t i A₁)
      (l s i A₀ * transport H A₀ A₁ (g s) B * m s i A₁) s

end Exterior

end Branch
end Record
end Hubbard.Electron

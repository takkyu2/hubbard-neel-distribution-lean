module

public import Hubbard.CutJoin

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

omit [Fintype I] in
theorem image_add (A B : Operator X) (b : Face) :
    imageAt (A+B) b = imageAt A b + imageAt B b := by
  cases b with
  | none => simp [imageAt]
  | some b => cases b <;> simp [imageAt]

theorem imageCL (X : Type) [Fintype X] (b : Face) :
    ∃ Q : Operator X →L[ℝ] Operator X, ∀ A, Q A = imageAt A b := by
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun A => imageAt A b
      map_add' := fun A B => image_add A B b
      map_smul' := ?_ },fun A => rfl⟩
  intro a A
  cases b with
  | none => simp [imageAt]
  | some b => cases b <;> simp [imageAt,cc_rsmul]

theorem image_near (b : Face) (ha : Near o Y A) : Near o Y (imageAt A b) := by
  cases b with
  | none => exact .zero
  | some b =>
    cases b
    · exact ha.conj
    · exact ha

theorem image_transport (hH : cc H = H) (A₀ A₁ A B : Operator X) (b : Face) :
    imageAt (transport H A₀ A₁ A B) b =
      transport H (imageAt A₀ b) (imageAt A₁ b) (imageAt A b) (imageAt B b) := by
  cases b with
  | none => simp [imageAt,transport,bracket]
  | some b =>
    cases b
    · simp only [imageAt,transport,bracket,map_add,map_sub,map_mul,hH]
    rfl

theorem Cut.images (h : Cut D p q L l m) (hs : s ∈ Icc p.1 q.1)
    (hg : HasDerivAt g B s) (hn : Near (spinOrder X) Y (g s))
    (hk : Near (spinOrder X) Y (transport H A₀ A₁ (g s) B)) :
    HasDerivAt (fun t => developed (l t) A₀ * insertAt I (g t) * developed (m t) A₁)
      (developed (l s) A₀ * insertAt I (transport H A₀ A₁ (g s) B) * developed (m s) A₁) s := by
  apply hasDerivAt_pi.mpr
  rintro ⟨i,b⟩
  obtain ⟨Q,hQ⟩ := imageCL X b
  have hd : HasDerivAt (fun t => imageAt (g t) b) (imageAt B b) s := by
    simpa only [Function.comp_def,hQ] using! Q.hasFDerivAt.comp_hasDerivAt s hg
  simp only [Pi.mul_apply,developed,insertAt,image_transport D.realH]
  exact h.move s hs i _ _ _ _ hd (image_near b hn)
    (by rw [← image_transport D.realH]; exact image_near b hk)

def along (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (l m : ℝ → Sheet I X) (A₀ A₁ : Operator X) (t : ℝ) :=
  D.eval x (U * developed (l t) A₀) (developed (m t) A₁ * V)

theorem Cut.along_d (h : Cut D p q L l m) (hs : s ∈ Icc p.1 q.1)
    (hg : HasDerivAt g B s) (hn : Near (spinOrder X) Y (g s))
    (hk : Near (spinOrder X) Y (transport H A₀ A₁ (g s) B))
    (x : ℂ) (U V : I × Face → Operator X) :
    HasDerivAt (fun t => D.along x U V l m A₀ A₁ t (g t))
      (D.along x U V l m A₀ A₁ s (transport H A₀ A₁ (g s) B)) s := by
  have hf := ((h.images hs hg hn hk).const_mul U).mul_const V
  have hx := (view D.z x D.size D.ℓ).hasFDerivAt.comp_hasDerivAt s hf
  simpa only [Function.comp_def,along,eval,observe_apply,mul_assoc] using! hx

omit [Fintype I] in
theorem developed_one (A : Operator X) : developed (1 : Sheet I X) A = 1 := rfl

theorem Cut.start_at (h : Cut D p q L l m) (x : ℂ) (U V : I × Face → Operator X)
    (A₀ A₁ : Operator X) :
    D.along x U V l m A₀ A₁ p.1 = D.eval x U (developed L A₁ * V) := by
  rw [along,h.start.1,h.start.2,developed_one,mul_one]

theorem Cut.end_at (h : Cut D p q L l m) (x : ℂ) (U V : I × Face → Operator X)
    (A₀ A₁ : Operator X) (ha : Near (spinOrder X) Y A) :
    D.along x U V l m A₀ A₁ q.1 A = D.eval x (U * developed L A₀) V A := by
  have he : developed (l q.1) A₀ * insertAt I A * developed (m q.1) A₁ =
      developed L A₀ * insertAt I A := by
    funext ⟨i,b⟩
    exact h.finish i _ _ _ (image_near b ha)
  simp only [along,eval,observe_apply]
  rw [← mul_assoc _ (developed _ _) V,mul_assoc U _ (insertAt I A),
    mul_assoc U _ (developed _ _),he,mul_assoc U (developed _ _) (insertAt I A)]

end Exterior

end Branch
end Record
end Hubbard.Electron

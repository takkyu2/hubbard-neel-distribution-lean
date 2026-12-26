module

public import Hubbard.CutElementary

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
variable {v u' : ℝ → Sheet I X}

def cutPrefix (q : Stamp) (L : Sheet I X) (l v : ℝ → Sheet I X) (t : ℝ) : Sheet I X :=
  if t ≤ q.1 then l t else L * v t

def cutSuffix (q : Stamp) (R : Sheet I X) (m u' : ℝ → Sheet I X) (t : ℝ) : Sheet I X :=
  if t ≤ q.1 then m t * R else u' t

theorem Cut.matching (hl : Cut D p q L l m) (hr : Cut D q w R v u')
    (i : I) (A₀ A₁ : Operator X) (ha : Near (spinOrder X) Y A) :
    l q.1 i A₀ * A * (m q.1 i A₁ * R i A₁) =
      L i A₀ * (v q.1 i A₀ * A * u' q.1 i A₁) := by
  rw [← mul_assoc,hl.finish _ _ _ _ ha,hr.start.1,hr.start.2]
  simp only [Pi.one_apply,one_mul,mul_assoc]

theorem Cut.paste (hl : Cut D p q L l m) (hr : Cut D q w R v u')
    (hs : s ∈ Icc p.1 w.1) (i : I) (A₀ A₁ : Operator X)
    (hg : HasDerivAt g B s) (hn : Near (spinOrder X) Y (g s))
    (hk : Near (spinOrder X) Y (transport H A₀ A₁ (g s) B)) :
    HasDerivAt
      (fun t => cutPrefix q L l v t i A₀ * g t * cutSuffix q R m u' t i A₁)
      (cutPrefix q L l v s i A₀ * transport H A₀ A₁ (g s) B * cutSuffix q R m u' s i A₁) s := by
  let C := transport H A₀ A₁ (g s) B
  let f₁ (t : ℝ) := l t i A₀ * g t * (m t i A₁ * R i A₁)
  let f₂ (t : ℝ) := L i A₀ * (v t i A₀ * g t * u' t i A₁)
  have hh := merge_deriv (t:=s) (s:=q.1) (f:=f₁) (g:=f₂)
    (f':=l s i A₀ * C * (m s i A₁ * R i A₁))
    (g':=L i A₀ * (v s i A₀ * C * u' s i A₁))
    (fun ht => by
      simpa only [f₁,C,mul_assoc] using!
        (hl.move _ ⟨hs.1,ht⟩ i _ _ _ _ hg hn hk).mul_const (R i A₁))
    (fun ht => (hr.move _ ⟨ht,hs.2⟩ i _ _ _ _ hg hn hk).const_mul (L i A₀))
    (by intro he; subst s; exact hl.matching hr i _ _ hn)
    (by intro he; rw [he]; exact hl.matching hr i _ _ hk)
  convert hh using 1
  · funext t
    simp only [cutPrefix,cutSuffix,f₁,f₂]
    split <;> simp only [Pi.mul_apply,mul_assoc]
  · unfold cutPrefix cutSuffix
    split <;> simp only [C,Pi.mul_apply,mul_assoc]

end Exterior

end Branch
end Record
end Hubbard.Electron

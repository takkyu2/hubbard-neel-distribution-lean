module

public import Hubbard.ExteriorPair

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

theorem Cut.trailing_d (h : Cut D p q L l m) (hs : q.1-s ∈ Icc p.1 q.1)
    (ha : Near (spinOrder X) Y A) (hk : Near (spinOrder X) Y (bracket H A))
    (x : ℂ) (U V : I × Face → Operator X) :
    HasDerivAt (fun z => D.reverseAt x U V q L l m 0 0 (q.1-z) A)
      (D.reverseAt x U V q L l m 0 0 (q.1-s) (bracket H A)) s := by
  have hh : Near (spinOrder X) Y (transport H 0 0 A 0) := by
    rw [transport_free];exact hk.neg
  have hd := h.reverse_d hs (hasDerivAt_const _ A) ha hh x U V
  simpa only [Function.comp_def,transport_free,map_neg,neg_smul,one_smul,neg_neg] using!
    hd.scomp s ((hasDerivAt_id' s).const_sub q.1)

theorem Cut.trailing_heat (h : Cut D p q L l m) (hs : q.1-s ∈ Icc p.1 q.1)
    (v : ℝ) (ha : Near (spinOrder X) Y (A * heat B (v-s)))
    (hk : Near (spinOrder X) Y (bracket H (A * heat B (v-s))))
    (x : ℂ) (U V : I × Face → Operator X) :
    HasDerivAt (fun z => D.reverseAt x U V q L l m 0 B (q.1-z) (A * heat B (v-z)))
      (D.reverseAt x U V q L l m 0 B (q.1-s) (bracket H (A * heat B (v-s)))) s := by
  have he (z : ℝ) : q.1-z-(q.1-v) = v-z := by ring
  have hf : transport H 0 B (A * heat B (q.1-s-(q.1-v)))
      (A * (heat B (q.1-s-(q.1-v)) * (-B))) = -bracket H (A * heat B (v-s)) := by
    simp only [he,transport,zero_mul,sub_zero,mul_neg,mul_assoc]
    abel
  have hd := h.reverse_d hs ((heat_past B (q.1-v) (q.1-s)).const_mul A)
    (by rw [he];exact ha)
    (A₀:=0) (A₁:=B) (by rw [hf];exact hk.neg) x U V
  rw [hf] at hd
  simpa only [Function.comp_def,he,map_neg,neg_smul,one_smul,neg_neg] using!
    hd.scomp s ((hasDerivAt_id' s).const_sub q.1)

end Exterior

end Branch
end Record
end Hubbard.Electron

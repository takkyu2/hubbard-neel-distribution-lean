module

public import Hubbard.ExteriorSample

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

def blip (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (q : Stamp) (L : Sheet I X) (l m : ℝ → Sheet I X) (B : Operator X) (u s : ℝ) :=
  D.reverseAt x U V q L l m 0 B (q.1-u*s)

theorem blip_start (D : Exterior Λ H Y I) (x : ℂ) (U V : I × Face → Operator X)
    (q : Stamp) (L : Sheet I X) (l m : ℝ → Sheet I X) (B : Operator X) (u : ℝ) :
    D.blip x U V q L l m B u 0 = D.eval x (U * developed L 0) V := by
  rw [blip,mul_zero,sub_zero,right_value]

theorem Cut.blip_deriv (h : Cut D p q L l m) (hs : q.1-u*s ∈ Icc p.1 q.1)
    (ha : Near (spinOrder X) Y A) (hk : Near (spinOrder X) Y (bracket H A))
    (hb : Near (spinOrder X) Y B) (x : ℂ) (U V : I × Face → Operator X) :
    HasDerivAt (fun t => D.blip x U V q L l m B u t A)
      (D.blip x U V q L l m B u s (u • kick H B A)) s := by
  have he : transport H 0 B A 0 = -kick H B A := by
    simp only [transport,kick,zero_mul,sub_zero,zero_sub];abel
  have hd := h.reverse_d hs (hasDerivAt_const _ _) ha
    (A₀:=0) (A₁:=B) (by rw [he];exact (hk.sub (ha.mul hb)).neg) x U V
  rw [he] at hd
  rw [map_smul]
  simpa only [Function.comp_def,blip,mul_one,map_neg,neg_smul,smul_neg,neg_neg] using!
    hd.scomp s (((hasDerivAt_id' s).const_mul u).const_sub q.1)

theorem blip_inside (hs : s ∈ Icc (0:ℝ) 2) (hu : 0 ≤ u) (hd : 2*u ≤ q.1-p.1) :
    q.1-u*s ∈ Icc p.1 q.1 :=
  ⟨by linarith [mul_le_mul_of_nonneg_left hs.2 hu],
    sub_le_self _ (mul_nonneg hu hs.1)⟩

end Exterior

end Branch
end Record
end Hubbard.Electron

noncomputable section
open Classical Filter Topology
open XY hiding price single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Hubbard.Electron.Record.Branch.Exterior
open Fermion Charge Exchange ChargeFlow Support Signal Set
variable {I : Type} [Fintype I]
variable {L : ℕ} {he : Even (L+3)} {Y Ω : Finset (Site L)}
    {r e T J v t u s R δ c : ℝ} {n d k m q N : ℕ}
local notation "Λ" => squareBox he
local notation "ω" => spinOrder (Site L)
local notation "K₀" => K he ω r e
local notation "𝒪" => Operator (Site L)
variable {D : Exterior (squareBox he) (K he (spinOrder (Site L)) r e) Ω I}
    {W : Operator (Site L) →L[ℝ] ℝ} {Z : ℝ → Operator (Site L) →L[ℝ] ℝ}
    {i j : Site L} {A B : Operator (Site L)}

variable {p a b f : Stamp} {J₀ J₁ J₂ : Sheet I (Site L)}
    {l h' : ℝ → Sheet I (Site L)} {x : ℂ} {U V : I × Face → Operator (Site L)}

theorem Cut.flash (h : Cut D p a J₀ l h') (ht : 0 ≤ u) (hd : 2*u ≤ a.1-p.1)
    (hu : D.Piece D.p p U) (hv : D.Piece a D.q V) (hx : ‖x‖ ≤ 1)
    (hy : Halo.grow Y (n+1) ⊆ Ω) (hB : Mask.Admissible ω Ω B) :
    Flash he ω (Halo.grow Y n) u r e B (D.blip x U V a J₀ l h' B u) := by
  have hy₀ := (Halo.grow_mono Y (Nat.le_add_right ..)).trans hy
  constructor
  · intro s hs d A ha
    have hn := ha.mono hy₀
    rw [blip,h.back_eq _ _ _ _ _ _ (Near.spend hn)]
    exact h.unit (blip_inside hs ht hd) hu hv (no_penalty ..) hB hx hn
  intro s hs d A ha
  have hn := Near.spend ha
  exact h.blip_deriv (blip_inside hs ht hd) (hn.mono hy₀)
    ((hn.generator he r 1 e).mono hy) (Near.allowed hB) x U V

end Hubbard.Electron.Record.Branch.Exterior

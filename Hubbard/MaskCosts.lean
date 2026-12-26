module

public import Hubbard.DeepFamily
public import Hubbard.AveragedRead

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

open Cube.Polynomial
variable {δ θ ξ α η : ℝ} {k m n : ℕ}

/-- Complex linear combinations of local diagonal products. -/
inductive MaskCost (Y : Finset X) : Operator X → ℝ → Prop
  | basic {A : Operator X} (h : Charge.Mask.Product Y A) : MaskCost Y A 1
  | scale {A : Operator X} {a : ℝ} (h : MaskCost Y A a) (z : ℂ) : MaskCost Y (z • A) (‖z‖*a)
  | add {A B : Operator X} {a b : ℝ} (h : MaskCost Y A a) (g : MaskCost Y B b) : MaskCost Y (A+B) (a+b)
  | mono {A : Operator X} {a b : ℝ} (h : MaskCost Y A a) (ha : a ≤ b) : MaskCost Y A b

theorem MaskCost.nonneg (h : MaskCost Y A a) : 0 ≤ a := by
  induction h with
  | basic => exact zero_le_one
  | scale _ z ih => exact mul_nonneg (norm_nonneg _) ih
  | add _ _ ih ig => exact add_nonneg ih ig
  | mono _ ha ih => exact ih.trans ha

theorem MaskCost.prefix (h : Charge.Mask.Product Y A) (g : MaskCost Y B b) :
    MaskCost Y (A*B) b := by
  induction g with
  | basic hB => exact .basic (h.mul hB)
  | scale _ z ih => rw [Matrix.mul_smul];exact ih.scale z
  | add _ _ ih ig => rw [mul_add];exact ih.add ig
  | mono _ ha ih => exact ih.mono ha

theorem MaskCost.mul (h : MaskCost Y A a) (g : MaskCost Y B b) :
    MaskCost Y (A*B) (a*b) := by
  induction h with
  | basic hA => rw [one_mul];exact MaskCost.prefix hA g
  | scale _ z ih => rw [Matrix.smul_mul,mul_assoc];exact ih.scale z
  | add _ _ ih ig => rw [add_mul,add_mul];exact ih.add ig
  | mono _ ha ih => exact ih.mono (mul_le_mul_of_nonneg_right ha g.nonneg)

theorem MaskCost.factor {c : ℝ} (hc : 0 < c) (hi : i ∈ Y)
    {f : Charge.Mask.Table} (hf : Contract (fun a b => f a b / (c:ℂ))) :
    MaskCost Y (atSite i f) c := by
  have he : (c:ℂ) • atSite i (fun a b => f a b / (c:ℂ)) = atSite i f := by
    ext σ τ : 1
    by_cases h : σ = τ
    · subst τ
      simp [atSite,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc.ne')]
    simp [atSite,h]
  have hp : MaskCost Y _ 1 := .basic (.site hi _ hf)
  simpa only [he,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] using hp.scale (c:ℂ)

theorem MaskCost.extra (o : Ordering X) {v : Extra X} (hi : v.site ∈ Y) :
    MaskCost Y (v.op o) v.cost := by
  have h₀ := (MaskCost.basic (Charge.Mask.Product.one Y)).scale v.a
  have h₁ := (MaskCost.basic (Charge.Mask.Product.single o hi true)).scale v.up
  have h₂ := (MaskCost.basic (Charge.Mask.Product.single o hi false)).scale v.down
  simpa only [Extra.op,Extra.cost,specialSite,mul_one] using (h₀.add h₁).add h₂

def side (a c : ℝ) (s : Bool) : ℂ :=
  if s then (a:ℂ) + ↑(c/2) * Complex.I else (a:ℂ) + ↑(-c/2) * Complex.I

theorem side_le {c : ℝ} (ha : |a| ≤ 1) (s : Bool) :
    ‖side a c s‖ ≤ 1+c^2 := by
  have he := abs_le.mp ha
  have hh : a^2 ≤ 1 := by nlinarith [he.1,he.2]
  cases s <;> rw [side] <;> simp only [ite_true,Bool.false_eq_true,ite_false,
    Complex.norm_add_mul_I] <;> apply Real.sqrt_le_iff.mpr <;>
      constructor <;> nlinarith [sq_nonneg (c^2)]

theorem ordinary_split (o : Ordering X) (i : X) (a c : ℝ) :
    ordinary o i a c = (1/2:ℂ) •
      (atSite i (fun u _ => side a c u) + atSite i (fun _ v => side a c (!v))) := by
  rw [up_number o i (side a c),down_number o i (fun v => side a c (!v)),ordinary,sz]
  simp only [side,ite_true,ite_false,Bool.false_eq_true,Bool.not_true,Bool.not_false,
    Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  module

theorem MaskCost.ordinary (o : Ordering X) (hi : i ∈ Y) (ha : |a| ≤ 1) (c : ℝ) :
    MaskCost Y (Cube.Polynomial.ordinary o i a c) (1+c^2) := by
  have hp : 0 < 1+c^2 := by positivity
  have h (u : Bool) : ‖side a c u / (↑(1+c^2:ℝ):ℂ)‖ ≤ 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_one hp]
    exact side_le ha u
  have h₁ := MaskCost.factor (f:=fun u _ => side a c u) hp hi (Contract.up h)
  have h₂ := MaskCost.factor (f:=fun _ v => side a c (!v)) hp hi (Contract.down (fun v => h (!v)))
  rw [ordinary_split]
  refine ((h₁.add h₂).scale (1/2:ℂ)).mono ?_
  rw [norm_div,norm_one,Complex.norm_ofNat]
  linarith

theorem MaskCost.special (o : Ordering X) {l : List (Extra X)}
    (hs : ∀ i ∈ l, i.site ∈ Y) :
    MaskCost Y (l.map (Extra.op o)).prod (l.map Extra.cost).prod := by
  induction l with
  | nil => exact .basic (Charge.Mask.Product.one _)
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons]
    exact (MaskCost.extra o (hs i (by simp))).mul (ih (fun j hj => hs j (by simp [hj])))

theorem MaskCost.long (o : Ordering X) {l : List (Phase X)}
    (hs : ∀ i ∈ l, i.site ∈ Y) (hf : ∀ i ∈ l, |i.a| ≤ 1 ∧ |i.c| ≤ θ) :
    MaskCost Y (l.map (Phase.op o)).prod (Real.exp (θ * Signal.amplitude l)) := by
  induction l with
  | nil => simpa [Signal.amplitude] using MaskCost.basic (Charge.Mask.Product.one (X:=X) Y)
  | cons i l ih =>
    have hg := ih (fun j hj => hs j (by simp [hj])) (fun j hj => hf j (by simp [hj]))
    obtain ⟨ha,hc⟩ := hf i (by simp)
    have hv := MaskCost.ordinary o (hs i (by simp)) ha i.c
    have h₁ : 1+i.c^2 ≤ Real.exp (θ * |i.c|) := by
      have h₂ := mul_le_mul_of_nonneg_right hc (abs_nonneg i.c)
      rw [← sq,sq_abs] at h₂
      linarith [Real.add_one_le_exp (θ * |i.c|)]
    rw [List.map_cons,List.prod_cons,
      show Signal.amplitude (i::l) = |i.c| + Signal.amplitude l by simp [Signal.amplitude],
      mul_add,Real.exp_add]
    exact (hv.mono h₁).mul hg

end Exterior

end Branch
end Record
end Hubbard.Electron

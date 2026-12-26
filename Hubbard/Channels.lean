module

public import Hubbard.Regular

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open scoped ComplexOrder
abbrev Channel (M : Type) [Fintype M] := Module.End ℂ (Op M)

def safe (o : Order M) (A : Channel M) :=
  ∀ f, regular o f → regular o (f.comp A)

def val (A : Channel M) (X : Op M) := (A X).trace

def cost (A : Channel M) : ℝ := Real.log (val A 1).re

structure Good (o : Order M) (A : Channel M) : Prop where
  avoids : safe o A
  positive : ∀ X, X.PosSemidef → (A X).PosSemidef
  survives : ∀ X, X.PosSemidef → (headVal X).re ≤ (headVal (A X)).re

variable {o} {A B C E : Channel M}

theorem safe.trace (h : safe o A) (hx : Upper o X) : val A X ≠ 0 :=
  h (Matrix.traceLinearMap _ ℂ ℂ) (fun _ hu => hu.trace) X hx

theorem safe.mul (ha : safe o A) (hb : safe o B) : safe o (A*B) :=
  fun f hf => hb _ (ha f hf)

theorem Good.one (o : Order M) : Good o 1 :=
  ⟨fun _ hf => hf,fun _ h => h,fun _ _ => le_rfl⟩

theorem Good.mul (ha : Good o A) (hb : Good o B) : Good o (A*B) :=
  ⟨ha.avoids.mul hb.avoids,fun X h => ha.positive _ (hb.positive X h),
    fun X h => (hb.survives X h).trans (ha.survives _ (hb.positive _ h))⟩

theorem Good.pow (ha : Good o A) (n : ℕ) : Good o (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one o
  | succ n ih => rw [pow_succ];exact ih.mul ha

theorem Good.real (ha : Good o A) : ↑(val A 1).re = val A 1 :=
  Complex.ext rfl (Complex.nonneg_iff.mp (ha.positive _ .one).trace_nonneg).2

theorem Good.lower (ha : Good o A) : 1 ≤ (val A 1).re := by
  have hs := ha.survives 1 .one
  rw [show headVal (1 : Op M) = 1 by simp [headVal],Complex.one_re] at hs
  rw [val,Matrix.trace,Complex.re_sum]
  exact hs.trans (Finset.single_le_sum (f := fun r => (A 1 r r).re)
    (fun _ _ => (Complex.nonneg_iff.mp (ha.positive _ .one).diag_nonneg).1) (Finset.mem_univ _))

theorem Good.pos (ha : Good o A) : 0 < (val A 1).re := lt_of_lt_of_le zero_lt_one ha.lower

def amp (P : Op M) : Channel M := LinearMap.mulLeftRight ℂ (P,Pᴴ)

@[simp] theorem amp_apply (P X : Op M) : amp P X = P*X*Pᴴ := rfl

theorem good_increment (P : Op M) {r : ℝ} (hr : 0 ≤ r)
    (h : safe o (1 + (r:ℂ) • amp P)) : Good o (1 + (r:ℂ) • amp P) := by
  have hp (X : Op M) (hx : X.PosSemidef) : ((r:ℂ) • amp P X).PosSemidef :=
    (hx.mul_mul_conjTranspose_same P).smul (Complex.nonneg_iff.mpr ⟨hr,rfl⟩)
  refine ⟨h,fun X hx => hx.add (hp X hx),fun X hx => ?_⟩
  change (headVal X).re ≤ (headVal X + headVal _).re
  rw [Complex.add_re]
  exact le_add_of_nonneg_right (Complex.nonneg_iff.mp (hp X hx).diag_nonneg).1

variable (o)

def up (i : M) (z : ℂ) : Channel M := 1 + z • amp (c o i true)

def down (i : M) (z : ℂ) : Channel M := 1 + z • amp (c o i false)

def charge (i : M) (r : ℝ) : Channel M := 1 + (r:ℂ) • amp (c o i true * c o i false)

def hop (i j : M) (s : ℝ) : Channel M := amp (free o i j s)

theorem up_apply (i : M) (z : ℂ) (X : Op M) : up o i z X = birth o i z X := by
  change X + z • amp (c o i true) X = _
  simp [birth,c_adj]

theorem down_apply (i : M) (z : ℂ) (X : Op M) : down o i z X = death o i (-z) X := by
  change X + z • amp (c o i false) X = _
  simp [death,c_adj]

theorem charge_apply (i : M) (r : ℝ) (X : Op M) : charge o i r X = interact o i r X := by
  change X + (r:ℂ) • amp (c o i true * c o i false) X = _
  simp [interact,sandwich,c_adj]

theorem hop_apply (i j : M) (s : ℝ) (X : Op M) : hop o i j s X = move o i j s X := by
  simp [hop,free,move,c_adj]

end Transverse
end Hubbard

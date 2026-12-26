module

public import Hubbard.UpperTrace
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

theorem quadratic_step {a b c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ t : ℂ, 0 ≤ t.im → a + b*t + c*t^2 ≠ 0) : a - r*c ≠ 0 := by
  intro he
  have h0 : a ≠ 0 := by simpa using hp 0 le_rfl
  have ha := sub_eq_zero.mp he
  have hc : c ≠ 0 := fun hh => h0 (by simp [ha,hh])
  let x := -b/(2*c)
  have hb : b = -(2*c)*x := by
    unfold x
    field_simp
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x^2-(r:ℂ)) (n := 2) (by decide)
  have h1 : (x+z).im < 0 := by
    by_contra! hh
    apply hp _ hh
    rw [ha,hb]
    linear_combination c*hz
  have h2 : (x-z).im < 0 := by
    by_contra! hh
    apply hp _ hh
    rw [ha,hb]
    linear_combination c*hz
  have hn : x+z ≠ 0 := fun h => by simp [h] at h1
  have h3 : x-z = (r:ℂ)/(x+z) := by
    apply (eq_div_iff hn).mpr
    linear_combination -hz
  rw [h3] at h2
  apply h2.not_ge
  rw [div_eq_mul_inv,mul_comm,Complex.im_mul_ofReal,Complex.inv_im]
  exact mul_nonneg (div_nonneg (neg_nonneg.mpr h1.le) (Complex.normSq_nonneg _)) hr

def sandwich (i : M) (X : Op M) :=
  c o i true * c o i false * X * (c o i true * c o i false)

def interact (i : M) (r : ℝ) (X : Op M) := X + (r:ℂ) • sandwich o i X

def regular (o : Order M) (f : Op M →ₗ[ℂ] ℂ) := ∀ X, Upper o X → f X ≠ 0

theorem regular_interact {f : Op M →ₗ[ℂ] ℂ} (hf : regular o f) (i : M)
    {r : ℝ} (hr : 0 ≤ r) (X : Op M) (h : Upper o X) : f (interact o i r X) ≠ 0 := by
  rw [interact,map_add,map_smul,smul_eq_mul,← neg_neg (f (sandwich _ _ _)),mul_neg,← sub_eq_add_neg]
  apply quadratic_step (b := f (c o i true * X * c o i false) -
      f (c o i false * X * c o i true)) hr
  intro t ht
  have hn := hf _ ((h.death i ht).birth i ht)
  simp only [birth,death,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,map_add,
    map_smul,map_sub,smul_eq_mul,mul_assoc] at hn
  unfold sandwich
  convert hn using 1
  simp only [mul_assoc]
  ring

end Transverse
end Hubbard

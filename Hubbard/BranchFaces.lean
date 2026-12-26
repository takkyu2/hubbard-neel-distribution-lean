module

public import Hubbard.PhysicalPath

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

abbrev Face := Option Bool

def face (x : ℂ) : Face → ℂ
  | none => 1
  | some true => x
  | some false => conj x

theorem face_mul (x y : ℂ) : face (x*y) = face x * face y := by
  funext b
  cases b with
  | none => simp [face]
  | some b => cases b <;> simp [face]

theorem face_one : face 1 = 1 := by
  funext b
  cases b with
  | none => rfl
  | some b => cases b <;> simp [face]

def tagged (v : I → ℂ) (x : ℂ) : I × Face → ℂ := fun p => v p.1 * face x p.2

def expand (M : Submonoid (I → ℂ)) : Submonoid ((I × Face) → ℂ) where
  carrier := {w | ∃ v ∈ M, ∃ x : ℂ, ‖x‖ ≤ 1 ∧ w = tagged v x}
  one_mem' := ⟨1,M.one_mem,1,by simp,by ext; simp [tagged,face_one]⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,x,hx,rfl⟩ ⟨v,hv,y,hy,rfl⟩
    refine ⟨u*v,M.mul_mem hu hv,x*y,?_,?_⟩
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
    · funext p
      simp only [tagged,Pi.mul_apply,face_mul]
      ring

def Room (M : Submonoid (I → ℂ)) (z : I → ℂ) (a : ℝ) :=
  ∀ v ∈ M, ‖∑ i, z i * v i‖ ≤ a

variable {z : I → ℂ} {x : ℂ} {s : ℝ}

omit [Fintype I] in
theorem expand.invariant {v : I → ℂ} (hv : v ∈ M) :
    (fun p : I × Face => v p.1) ∈ expand M :=
  ⟨v,hv,1,by simp,by ext; simp [tagged,face_one]⟩

omit [Fintype I] in
theorem expand.entry (M : Submonoid (I → ℂ)) (hx : ‖x‖ ≤ 1) :
    (fun p : I × Face => face x p.2) ∈ expand M :=
  ⟨1,M.one_mem,x,hx,by ext; simp [tagged]⟩

def factor (s : ℝ) (x : ℂ) : Face → ℂ
  | none => 1
  | some b => Complex.I * (s:ℂ)/2 * face x (some b)

def enlarge (s : ℝ) (x : ℂ) (z : I → ℂ) : I × Face → ℂ :=
  fun p => z p.1 * factor s x p.2

theorem factor_sum (s : ℝ) (x y : ℂ) :
    ∑ b, factor s x b * face y b = 1 + Complex.I * (s:ℂ) * ((x*y).re:ℂ) := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [factor,face,Complex.re_eq_add_conj,map_mul]
  ring

theorem factor_bound (s : ℝ) {y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖∑ b, factor s x b * face y b‖ ≤ 1+s^2/2 := by
  rw [factor_sum]
  have h : |(x*y).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
    (by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re]
  have hr : (x*y).re^2 ≤ 1 := by nlinarith [sq_abs (x*y).re,abs_nonneg (x*y).re]
  rw [Complex.mul_re] at hr
  nlinarith only [mul_le_of_le_one_right (sq_nonneg s) hr,sq_nonneg (s^2)]

theorem Room.grow (h : Room M z a) (s : ℝ) (hx : ‖x‖ ≤ 1) :
    Room (expand M) (enlarge s x z) (a*(1+s^2/2)) := by
  rintro _ ⟨v,hv,y,hy,rfl⟩
  have he : ∑ p, enlarge s x z p * tagged v y p =
      (∑ i, z i * v i) * ∑ b, factor s x b * face y b := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold enlarge tagged
    ring
  rw [he,norm_mul]
  exact mul_le_mul (h v hv) (factor_bound _ hx hy) (norm_nonneg _)
    ((norm_nonneg _).trans (h v hv))

theorem Room.contract {Λ : Lattice X} (h : Room M z a) (ha : 0 < a)
    (g : Physical Λ M F) : ‖∑ i, z i • F i‖ ≤ a := by
  let t := ((a:ℂ)⁻¹)
  have hh : Budget M (fun i => t*z i) := by
    intro v hv
    simp only [mul_assoc,← Finset.mul_sum]
    rw [norm_mul,show ‖t‖ = a⁻¹ by simp [t,abs_of_pos ha],inv_mul_le_iff₀ ha,mul_one]
    exact h v hv
  have hb := g.contract hh
  simp only [mul_smul,← Finset.smul_sum] at hb
  rwa [norm_smul,show ‖t‖ = a⁻¹ by simp [t,abs_of_pos ha],inv_mul_le_iff₀ ha,mul_one] at hb

end Branch
end Record
end Hubbard.Electron

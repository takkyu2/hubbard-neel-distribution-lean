module

public import Hubbard.FieldSteps

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Charge Electron.Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
variable (Λ : Electron.Lattice M) {i j k : M} {F G : Operator M} {r u : ℝ}

variable {K : Edge M → Bool → ℝ} {v a : M → ℝ} {ψ : Ket M} {p B : ℝ}

def gap (n : ℕ) := Real.exp (-(n:ℝ))
def midpoint (n : ℕ) := Real.exp (-(n:ℝ) - 1/2)

theorem gap_pos (n : ℕ) : 0 < gap n := Real.exp_pos _

@[simp] theorem gap_zero : gap 0 = 1 := by simp [gap]

@[simp] theorem gap_left (n : ℕ) :
    Real.exp (1/2) * midpoint n = gap n := by
  rw [midpoint,gap,← Real.exp_add]
  congr 1
  ring

@[simp] theorem gap_right (n : ℕ) :
    Real.exp (-(1/2)) * midpoint n = gap (n+1) := by
  rw [midpoint,gap,← Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem rescale (r u : ℝ) (v f g : M → ℝ) (x y a b : ℝ) :
    response Λ r u v (fun i => x*f i) (fun i => y*g i) a b =
      response Λ r u v f g (a*x) (b*y) := by
  unfold response signal
  simp only [mul_assoc]

variable {Λ} {s f g : M → ℝ}

theorem mixed_grid (hΛ : Four Λ) (hr : 0 ≤ r) (hu : 0 < u)
    (hs : Smooth Λ s) (hB : 0 ≤ B)
    (hv : ∀ e : Edge M, s e.1 ≠ s (tip Λ e) → |v e.1| ≤ B)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (he : ∀ i, f i ≠ 0 → s i = 1/2) (hd : ∀ i, g i ≠ 0 → s i = -(1/2))
    (N : ℕ) :
    |response Λ r u v f g 1 1 - response Λ r u v f g 1 (gap N) -
      response Λ r u v f g (gap N) 1 + response Λ r u v f g (gap N) (gap N)| ≤
    (N:ℝ)^2 * (4 * ((B + 1088*(r^2/u))*dirichlet Λ s)) := by
  have hstep (i j : ℕ) := mixed_cell hΛ hr hu hs hB hv
    (f := fun k => midpoint i * f k) (g := fun k => midpoint j * g k)
    (fun k => mul_nonneg (Real.exp_pos _).le (hf k))
    (fun k => mul_nonneg (Real.exp_pos _).le (hg k)) (x := 1/2) (by norm_num)
    (fun k hk => he k (right_ne_zero_of_mul hk)) (fun k hk => hd k (right_ne_zero_of_mul hk))
  simp only [rescale,gap_left,gap_right] at hstep
  simpa only [gap_zero] using
    tiled (fun i j => response Λ r u v f g (gap i) (gap j)) hstep N

theorem mixed_source (hΛ : Four Λ) (hr : 0 ≤ r) (hu : 0 < u)
    (hs : Smooth Λ s) (hB : 0 ≤ B)
    (hv : ∀ e : Edge M, s e.1 ≠ s (tip Λ e) → |v e.1| ≤ B)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (he : ∀ i, f i ≠ 0 → s i = 1/2) (hd : ∀ i, g i ≠ 0 → s i = -(1/2))
    (N : ℕ) :
    |uniformP Λ r u v (f+g) - uniformP Λ r u v f -
      uniformP Λ r u v g + uniformP Λ r u v 0| ≤
    (N:ℝ)^2 * (4 * ((B + 1088*(r^2/u))*dirichlet Λ s)) +
      2*gap N * ((∑ i, f i)+(∑ i, g i)) := by
  have h := mixed_grid hΛ hr hu hs hB hv hf hg he hd N
  have hx := response_lip Λ r u v hf hg 1 (gap N) 1 0
  have hy := response_lip Λ r u v hf hg (gap N) 1 0 1
  have hz := response_lip Λ r u v hf hg (gap N) (gap N) 0 0
  unfold response signal at h hx hy hz
  simp only [sub_self,abs_zero,zero_mul,one_mul,sub_zero,
    abs_of_pos (gap_pos N),zero_add,add_zero] at h hx hy hz
  rw [show f+g = (fun i => f i + g i) by rfl,
    show (0 : M → ℝ) = (fun _ => 0) by rfl]
  rw [abs_le] at h hx hy hz ⊢
  constructor <;> linarith only [h.1,h.2,hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

end Transverse
end Hubbard

module

public import Hubbard.BendPrice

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

theorem Xle (i : M) (hn : mass ψ = 1) : |(ev ψ (Xsite Λ i)).re| ≤ 1 := by
  have hh := spin_variance (Xadj Λ i) hn
  have hl := spin_variance (show (-Xsite Λ i)ᴴ = -Xsite Λ i by rw [Matrix.conjTranspose_neg,Xadj]) hn
  rw [Xsq] at hh
  have he : ev ψ (-Xsite Λ i) = -ev ψ (Xsite Λ i) := by
    simp [ev,Matrix.neg_mulVec,Finset.sum_neg_distrib]
  rw [neg_mul_neg,Xsq,he,Complex.neg_re] at hl
  exact abs_le.mpr (by constructor <;> linarith [good_le i hn])

theorem network_field_diff (u : ℝ) (K : Edge M → Bool → ℝ) (v w a b : M → ℝ) (ψ : Ket M) :
    (ev ψ (network Λ u K v a - network Λ u K w b)).re =
      ∑ i, ((v i - w i)*(ev ψ (Zsite i)).re + (a i - b i)*(ev ψ (Xsite Λ i)).re) := by
  rw [network,network,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,ev_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [energyAt,ev_sub,ev_add,ev_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul]
  ring

theorem uniformP_le (r u : ℝ) (v a b : M → ℝ) :
    uniformP Λ r u v a ≤ uniformP Λ r u v b + ∑ i, |a i - b i| := by
  apply (network_peak ..).compare (network_peak ..)
  intro ψ hn _
  rw [network_field_diff]
  apply Finset.sum_le_sum
  intro i _
  rw [sub_self,zero_mul,zero_add]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Xle Λ i hn)

theorem uniformP_lip (r u : ℝ) (v a b : M → ℝ) :
    |uniformP Λ r u v a - uniformP Λ r u v b| ≤ ∑ i, |a i - b i| := by
  have h := uniformP_le Λ r u v b a
  simp only [abs_sub_comm (b _) (a _)] at h
  rw [abs_le]
  constructor <;> linarith only [uniformP_le Λ r u v a b,h]

theorem response_lip (r u : ℝ) (v : M → ℝ) {f g : M → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (x y z w : ℝ) :
    |response Λ r u v f g x y - response Λ r u v f g z w| ≤
      |x-z| * (∑ i, f i) + |y-w| * ∑ i, g i := by
  apply (uniformP_lip ..).trans
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [signal,signal,show x*f i + y*g i - (z*f i+w*g i) = (x-z)*f i+(y-w)*g i by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (hf i),abs_of_nonneg (hg i)]

theorem walk (F : ℕ → ℝ) {d : ℝ} (h : ∀ i, |F i - F (i+1)| ≤ d) (N : ℕ) :
    |F 0 - F N| ≤ N*d := by
  rw [← Finset.sum_range_sub']
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ d (fun i _ => h i)).trans_eq
      (by rw [nsmul_eq_mul,Finset.card_range]))

theorem tiled (F : ℕ → ℕ → ℝ) {d : ℝ}
    (h : ∀ i j, |F i j-F i (j+1)-F (i+1) j+F (i+1) (j+1)| ≤ d) (N : ℕ) :
    |F 0 0-F 0 N-F N 0+F N N| ≤ (N:ℝ)^2*d := by
  rw [show F 0 0-F 0 N-F N 0+F N N = F 0 0-F 0 N-(F N 0-F N N) by ring,show (N:ℝ)^2*d = N*(N*d) by ring]
  apply walk (fun i => F i 0-F i N)
  intro i
  have h₁ (j : ℕ) : |F i j-F (i+1) j - (F i (j+1)-F (i+1) (j+1))| ≤ d := by
    convert h i j using 2
    ring
  convert walk (fun j => F i j-F (i+1) j) h₁ N using 2
  ring

end Transverse
end Hubbard

module

public import Hubbard.PinnedSite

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

variable {ψ : Ket M}

theorem reset_peak {p : ℝ} (h : Peak F p) (i : M) (hn : mass ψ = 1)
    (he : (ev ψ F).re = p) : (ev ψ (F - resetAt Λ i F)).re ≥ 0 := by
  have hh := reset_positive Λ i h.1
  rw [← Complex.coe_smul,map_sub,map_smul,reset_one] at hh
  have hx : 0 ≤ (ev ψ ((p:ℂ) • 1 - resetAt Λ i F)).re := hh.re_dotProduct_nonneg _
  rw [ev_sub,ev_smul,ev_one,hn,Complex.ofReal_one,mul_one,Complex.sub_re,
    Complex.ofReal_re] at hx
  rw [ev_sub,Complex.sub_re,he]
  exact hx

theorem spin_variance {A : Operator M} (ha : Aᴴ = A) (hn : mass ψ = 1) :
    2*(ev ψ A).re ≤ 1 + (ev ψ (A*A)).re := by
  have h : 0 ≤ (ev ψ ((1-A)ᴴ * (1-A))).re := by
    rw [ev_square,Complex.ofReal_re];exact mass_nonneg _
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,ha,sub_mul,one_mul,mul_sub,mul_one,
    ev_sub,ev_sub,ev_sub,ev_one,hn,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    Complex.ofReal_re] at h
  linarith

theorem good_le (i : M) (hn : mass ψ = 1) : (ev ψ (good i)).re ≤ 1 := by
  rw [good,ev_sub,ev_one,hn,Complex.sub_re,Complex.ofReal_re]
  exact sub_le_self _ (proj_nn ψ (bad_adj i) (bad_sq i))

theorem Zle (i : M) (hn : mass ψ = 1) : |(ev ψ (Zsite i)).re| ≤ 1 := by
  have hh := spin_variance (Zadj i) hn
  have hl := spin_variance (show (-Zsite i)ᴴ = -Zsite i by rw [Matrix.conjTranspose_neg,Zadj]) hn
  rw [Zsq] at hh
  rw [neg_mul_neg,Zsq,show ev ψ (-Zsite i) = -ev ψ (Zsite i) by simp [ev,Matrix.neg_mulVec,Finset.sum_neg_distrib],Complex.neg_re] at hl
  exact abs_le.mpr (by constructor <;> linarith [good_le i hn])

theorem XZle (i : M) (hn : mass ψ = 1) :
    (ev ψ (Zsite i)).re^2 ≤ 2*(1 - (ev ψ (Xsite Λ i)).re) := by
  let z := (ev ψ (Zsite i)).re
  let W := Xsite Λ i + (z:ℂ) • Zsite i
  have hw : Wᴴ = W := by
    simp only [W,Matrix.conjTranspose_add,Xadj,Matrix.conjTranspose_smul,
      Zadj,Complex.star_def,Complex.conj_ofReal]
  have hs : W * W = ((1 + z^2 : ℝ):ℂ) • good i := by
    unfold W
    rw [add_mul,mul_add,mul_add,Xsq,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_smul,Zsq,anticommute]
    push_cast
    module
  have ht := spin_variance hw hn
  rw [hs,ev_smul,Complex.re_ofReal_mul] at ht
  have he : (ev ψ W).re = (ev ψ (Xsite Λ i)).re + z*z := by
    unfold W
    rw [ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul]
  rw [he] at ht
  change z^2 ≤ _
  linarith [mul_le_mul_of_nonneg_left (good_le i hn) (by positivity : 0 ≤ 1+z^2)]

end Transverse
end Hubbard

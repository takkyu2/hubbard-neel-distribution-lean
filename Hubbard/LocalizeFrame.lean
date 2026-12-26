module

public import Hubbard.RecordKernel

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange
namespace IMS
variable {X : Type} [Fintype X] {G : Lattice X} {o : Ordering X}
    {i j k : X} {Y : Finset X} {A B : Operator X} {t u e : ℝ}
    {p q : Config X} {f g : Config X → ℝ} {ι : Type} [Fintype ι]

namespace Frame
variable (D : Frame o) (v : Ket X)

def pair (A : Operator X) (F : Config X → Config X → ℝ) :=
  ∑ p, ∑ q, F p q * D.element v A p q

def jump (f : Config X → ℝ) (p q : Config X) := (f p - f q)^2

theorem pair_symm (h : Aᴴ = A) (F : Config X → Config X → ℝ) :
    D.pair v A F = D.pair v A (fun p q => F q p) := by
  rw [pair,pair,Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    congrArg (F p q * ·) (D.element_adj v h p q)

theorem pair_left (A : Operator X) (f : Config X → ℝ) :
    D.pair v A (fun p _ => f p) = (ev v (D.diag f * A)).re := by
  simpa only [diag_one,mul_one,pair] using (D.form v A f (fun _ => 1)).symm

theorem localization (h : Aᴴ = A) (f : Config X → ℝ) :
    (ev (D.wave v f) A).re =
      (ev v (D.diag (fun p => f p^2)*A)).re - D.pair v A (jump f)/2 := by
  have hz := D.pair_symm v h (fun p _ => f p^2)
  rw [D.diag_cost,← D.pair_left,eq_sub_iff_add_eq,← mul_right_cancel_iff_of_pos
    (show (0:ℝ)<2 by norm_num),add_mul,div_mul_cancel₀ _ (by norm_num),
    show D.pair v A (fun p _ => f p ^ 2)*2 = D.pair v A (fun p _ => f p ^ 2) +
      D.pair v A (fun _ q => f q^2) by rw [← hz];ring]
  simp only [pair,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold jump
  ring

theorem pair_list (A : Operator X) (F : ι → Config X → Config X → ℝ) :
    ∑ a, D.pair v A (F a) = D.pair v A (fun p q => ∑ a, F a p q) := by
  simp only [pair,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

theorem diag_list (f : ι → Config X → ℝ) :
    ∑ a, D.diag (f a) = D.diag (fun p => ∑ a, f a p) := by
  simp only [diag,Complex.ofReal_sum,Finset.sum_smul]
  exact Finset.sum_comm

theorem partition (h : Aᴴ = A) (f : ι → Config X → ℝ) (hf : ∀ p, ∑ a, f a p^2 = 1) :
    ∑ a, (ev (D.wave v (f a)) A).re =
      (ev v A).re - D.pair v A (fun p q => ∑ a, jump (f a) p q)/2 := by
  simp only [D.localization v h,Finset.sum_sub_distrib,← Complex.re_sum,← ev_sum,← Finset.sum_mul,
    ← Finset.sum_div]
  rw [D.pair_list v A (fun a => jump (f a)),D.diag_list (fun a p => f a p^2)]
  simp only [hf,D.diag_one,one_mul]

theorem element_wave (A : Operator X) (f : Config X → ℝ) (p q : Config X) :
    D.element (D.wave v f) A p q = f p * f q * D.element v A p q := by
  rw [element,wave,ev_post,D.diag_adj,← mul_assoc _ _ (D.P q),
    ← mul_assoc _ (D.P p),D.diag_right,mul_assoc _ (D.P q),D.diag_left,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_smul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,element,mul_assoc (f p)]

theorem pair_wave (A : Operator X) (f : Config X → ℝ) (F : Config X → Config X → ℝ) :
    D.pair (D.wave v f) A F = D.pair v A (fun p q => F p q * (f p * f q)) := by
  simp only [pair,D.element_wave,mul_assoc]

end Frame

end IMS
end Hubbard.Electron

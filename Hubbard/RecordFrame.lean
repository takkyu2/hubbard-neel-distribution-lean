module

public import Hubbard.LocalDeletion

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

/-- Only two sites of a binary record may change. -/
def Step (i j : X) (p q : Config X) : Prop := ∀ k, k ≠ i → k ≠ j → p k = q k

omit [Fintype X] in
theorem Step.symm (h : Step i j p q) : Step i j q p := fun k a b => (h k a b).symm

def options (i j : X) (p : Config X) := Finset.univ.filter (Step i j p)

theorem step_mem : q ∈ options i j p ↔ Step i j p q := by simp [options]

theorem options_bound (i j : X) (p : Config X) : (options i j p).card ≤ 4 := by
  have h : Set.InjOn (fun q : Config X => (q i, q j)) (↑(options i j p)) := by
    intro x hx y hy he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    funext k
    by_cases a : k = i
    · exact a.symm ▸ hi
    by_cases b : k = j
    · exact b.symm ▸ hj
    exact (step_mem.mp hx k a b).symm.trans (step_mem.mp hy k a b)
  rw [← Finset.card_image_of_injOn h]
  exact (Finset.card_le_univ _).trans (by simp)

theorem steps_sum (i j : X) {F : Config X → ℝ} (h : ∀ p, 0 ≤ F p) :
    ∑ p, ∑ q ∈ options i j p, (F p + F q) ≤ 8 * ∑ p, F p := by
  have ht : (∑ p, ∑ q ∈ options i j p, F q) = ∑ p, ∑ _q ∈ options i j p, F p := by
    simp only [options,Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      if_congr ⟨Step.symm,Step.symm⟩ rfl rfl
  simp only [Finset.sum_add_distrib,ht,Finset.sum_const,nsmul_eq_mul]
  have hx : (∑ p, ((options i j p).card:ℝ)*F p) ≤ 4*∑ p, F p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast options_bound i j p) (h p)
  linarith

/-- A sitewise binary projective measurement adapted to the Hubbard bonds.
Its outcomes can have arbitrary multiplicities. -/
structure Frame (o : Ordering X) where
  P : Config X → Operator X
  adj : ∀ p, (P p)ᴴ = P p
  sq : ∀ p, P p * P p = P p
  orth : ∀ {p q}, p ≠ q → P p * P q = 0
  total : ∑ p, P p = 1
  defects : ∀ p i, Commute (P p) (bad i)
  number : ∀ p, Commute (P p) (N o true + N o false)
  sparse : ∀ {p q i j}, ¬Step i j p q → P p * transfer o i j * P q = 0

namespace Frame
variable (D : Frame o) (v : Ket X)

def diag (f : Config X → ℝ) := ∑ p, (f p:ℂ) • D.P p

def wave (f : Config X → ℝ) := D.diag f *ᵥ v

theorem diag_left (f : Config X → ℝ) (q : Config X) :
    D.P q * D.diag f = (f q:ℂ) • D.P q := by
  rw [diag,Finset.mul_sum,Finset.sum_eq_single q]
  · rw [Matrix.mul_smul,D.sq]
  · intro p _ hp
    rw [Matrix.mul_smul,D.orth (Ne.symm hp),smul_zero]
  simp

theorem diag_adj (f : Config X → ℝ) : (D.diag f)ᴴ = D.diag f := by
  simp only [diag,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,D.adj]

theorem diag_right (f : Config X → ℝ) (q : Config X) :
    D.diag f * D.P q = (f q:ℂ) • D.P q := by
  simpa only [Matrix.conjTranspose_mul,D.diag_adj,D.adj,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal] using congrArg Matrix.conjTranspose (D.diag_left f q)

theorem diag_mul (f g : Config X → ℝ) :
    D.diag f * D.diag g = D.diag (fun p => f p*g p) := by
  unfold diag
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by
    rw [Matrix.smul_mul,← diag,diag_left,smul_smul,Complex.ofReal_mul]

theorem half (f : Config X → ℝ) (hv : Half o v) : Half o (D.wave v f) := by
  have hc : Commute (D.diag f) (N o true + N o false) :=
    Commute.sum_left _ _ _ fun p _ => (D.number p).smul_left _
  rw [Half,wave,Matrix.mulVec_mulVec,← hc.eq,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul]

end Frame

end IMS
end Hubbard.Electron

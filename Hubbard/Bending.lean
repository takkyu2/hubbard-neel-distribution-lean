module

public import Hubbard.AlignedField

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Record.Branch
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
local notation "τ" => order M
variable {Λ : Electron.Lattice M} {r u : ℝ} {F G : Operator M}

def directed (i j : M) := bilinear ω i true j true

def bend (Λ : Electron.Lattice M) (r : ℝ) (s : M → ℝ) :=
  ∑ i, ∑ b, ((r*(Real.cosh (s i - s (Λ.next i b)) - 1):ℝ):ℂ) • link ω i (Λ.next i b) true

def drift (Λ : Electron.Lattice M) (r : ℝ) (s : M → ℝ) :=
  ∑ i, ∑ b, ((r*Real.sinh (s i - s (Λ.next i b)):ℝ):ℂ) •
    (directed i (Λ.next i b) - directed (Λ.next i b) i)

theorem bend_adj (Λ : Electron.Lattice M) (r : ℝ) (s : M → ℝ) :
    (bend Λ r s)ᴴ = bend Λ r s := by
  simp only [bend,link,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,bilinear_adj,add_comm]

theorem drift_adj (Λ : Electron.Lattice M) (r : ℝ) (s : M → ℝ) :
    (drift Λ r s)ᴴ = -drift Λ r s := by
  simp only [drift,directed,Matrix.conjTranspose_sum,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,bilinear_adj,
    ← Finset.sum_neg_distrib,← smul_neg,neg_sub]

theorem bend_neg (Λ : Electron.Lattice M) (r : ℝ) (s : M → ℝ) :
    bend Λ r (-s) = bend Λ r s := by
  have h (x y : ℝ) : -x - -y = -(x-y) := by ring
  simp only [bend,Pi.neg_apply,h,Real.cosh_neg]

theorem tilt_edge (r : ℝ) (s : M → ℝ) (i j : M) :
    tilt (gaugeUp s) ((r:ℂ) • ∑ d, link ω i j d) =
      ((r:ℂ) • ∑ d, link ω i j d) +
      ((r*(Real.cosh (s i - s j) - 1):ℝ):ℂ) • link ω i j true +
      ((r*Real.sinh (s i - s j):ℝ):ℂ) • (directed i j - directed j i) := by
  simp only [Fintype.sum_bool,directed,link,tilt_smul,tilt_add,tilt_bilinear,
    gaugeUp,ite_true,Bool.false_eq_true,ite_false,sub_self,Real.exp_zero,
    Complex.ofReal_one,one_smul]
  rw [Real.cosh_eq,Real.sinh_eq,neg_sub]
  push_cast
  module

theorem tilt_hopping (Λ : Electron.Lattice M) (r : ℝ) (s : M → ℝ) :
    tilt (gaugeUp s) ((r:ℂ) • hopping Λ ω) =
      (r:ℂ) • hopping Λ ω + bend Λ r s + drift Λ r s := by
  have he : (r:ℂ) • hopping Λ ω =
      ∑ i, ∑ b, (r:ℂ) • ∑ d, link ω i (Λ.next i b) d := by
    simp only [hopping,Finset.smul_sum]
  rw [he]
  simp only [tilt_sum]
  unfold bend drift
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => tilt_edge r s i (Λ.next i b)

theorem tilt_center (Λ : Electron.Lattice M) (r u : ℝ) (s : M → ℝ) :
    tilt (gaugeUp s) (-centered Λ ω r u) =
      -centered Λ ω r u + bend Λ r s + drift Λ r s := by
  have he : -centered Λ ω r u =
      (r:ℂ) • hopping Λ ω - (u:ℂ) • doublons ω +
        ((u:ℂ)/2) • (N ω true + N ω false - size M • 1) := by
    rw [centered,H,neg_smul]
    abel
  rw [he,tilt_add,tilt_sub,tilt_hopping]
  simp only [doublons,N,tilt_smul,tilt_mul,tilt_sum,tilt_add,tilt_sub,tilt_one,tilt_n]
  abel

theorem tilted (Λ : Electron.Lattice M) (r u : ℝ) (v : M → ℝ)
    {s f g : M → ℝ} {a b : ℝ} (hf : ∀ i, f i ≠ 0 → s i = a)
    (hg : ∀ i, g i ≠ 0 → s i = b) :
    tilt (gaugeUp s) (physical Λ r u v f g (Real.exp (-a)) (Real.exp a) (Real.exp (-b))
      (Real.exp b)) = physical Λ r u v f g 1 1 1 1 + bend Λ r s + drift Λ r s := by
  rw [physical,physical,tilt_add,tilt_add,tilt_add,tilt_center,tilt_long,
    tilt_transverse Λ hf,tilt_transverse Λ hg]
  abel

def bent (Λ : Electron.Lattice M) (r u : ℝ) (v f g s : M → ℝ) :=
  physical Λ r u v f g 1 1 1 1 + bend Λ r s

theorem bent_hermitian (Λ : Electron.Lattice M) (r u : ℝ) (v f g s : M → ℝ) :
    (bent Λ r u v f g s).IsHermitian :=
  (physical_hermitian ..).add (bend_adj ..)

theorem opposite (Λ : Electron.Lattice M) (r u : ℝ) (v : M → ℝ)
    {s f g : M → ℝ} {a b : ℝ} (hf : ∀ i, f i ≠ 0 → s i = a)
    (hg : ∀ i, g i ≠ 0 → s i = b) :
    HiRate (physical Λ r u v f g (Real.exp (-a)) (Real.exp a) (Real.exp (-b)) (Real.exp b))
      (pressure (bent Λ r u v f g s)) := by
  apply move_high (gaugeUp s)
  rw [tilted Λ r u v hf hg]
  exact high_skew (peak_pressure (bent_hermitian ..)).1 (drift_adj ..)

theorem mixed_response (Λ : Electron.Lattice M) (r : ℝ) (hu : 0 ≤ u) (v : M → ℝ)
    {f g s : M → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ i, f i ≠ 0 → s i = a) (hs' : ∀ i, g i ≠ 0 → s i = -a) :
    |level Λ r u v f g (Real.exp a) (Real.exp a) -
      level Λ r u v f g (Real.exp a) (Real.exp (-a)) -
      level Λ r u v f g (Real.exp (-a)) (Real.exp a) +
      level Λ r u v f g (Real.exp (-a)) (Real.exp (-a))| ≤
    4 * (pressure (bent Λ r u v f g s) - level Λ r u v f g 1 1) := by
  refine level_mixed Λ r hu v hf hg (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (neg_le_self ha)) (aligned Λ r u v f g a) ?_ ?_ ?_
  · simpa only [neg_neg] using aligned Λ r u v f g (-a)
  · have hx : ∀ i, f i ≠ 0 → (-s) i = -a := by
      intro i hi
      rw [Pi.neg_apply,hs i hi]
    have hy : ∀ i, g i ≠ 0 → (-s) i = a := by
      intro i hi
      rw [Pi.neg_apply,hs' i hi,neg_neg]
    simpa only [neg_neg,bent,bend_neg,add_sub_cancel] using opposite Λ r u v hx hy
  simpa only [neg_neg,add_sub_cancel] using opposite Λ r u v hs hs'

end Transverse
end Hubbard

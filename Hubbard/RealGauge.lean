module

public import Hubbard.PeakRate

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

def level (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (a b : ℝ) :=
  pressure (physical Λ r u v f g a a b b)

theorem rates_level (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (a b : ℝ) :
    Rates (rectangle τ (background Λ r u v) f g a a b b) (level Λ r u v f g a b) := by
  apply Rates.gate (conversion_gate Λ)
  rw [conversion_rectangle]
  exact (peak_pressure (physical_hermitian ..)).rates

theorem level_mixed (Λ : Electron.Lattice M) (r : ℝ) (hu : 0 ≤ u) (v : M → ℝ)
    {f g : M → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    {a b μ D : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (l : LoRate (physical Λ r u v f g a b a b) μ)
    (k : LoRate (physical Λ r u v f g b a b a) μ)
    (x : HiRate (physical Λ r u v f g b a a b) (μ+D))
    (y : HiRate (physical Λ r u v f g a b b a) (μ+D)) :
    |level Λ r u v f g b b - level Λ r u v f g b a -
      level Λ r u v f g a b + level Λ r u v f g a a| ≤ 4*D := by
  simp only [← conversion_rectangle] at l k x y
  exact rectangle_rates (approx_background Λ r hu v) hf hg ha hab
    (rates_level ..) (rates_level ..) (rates_level ..) (rates_level ..)
    (l.gate (conversion_gate Λ)) (k.gate (conversion_gate Λ))
    (x.gate (conversion_gate Λ)) (y.gate (conversion_gate Λ))

def gauge (s : M → ℝ) : Op M := D fun i => (Real.exp (s i) : ℂ)

theorem gauge_adj (s : M → ℝ) : (gauge s)ᴴ = gauge s := by
  ext r t
  by_cases hr : r = t
  · subst t
    simp [gauge,D,wavePhase,-Complex.ofReal_exp,apply_ite conj]
  simp [gauge,D,hr,Ne.symm hr]

theorem gauge_cancel (s : M → ℝ) : gauge s * gauge (-s) = 1 := by
  rw [gauge,gauge,D,D,Matrix.diagonal_mul_diagonal]
  have he (r : Config M) :
      wavePhase (fun i => (Real.exp (s i):ℂ)) r *
      wavePhase (fun i => (Real.exp ((-s) i):ℂ)) r = 1 := by
    rw [wavePhase,wavePhase,← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    cases r i <;> simp [← Complex.exp_add]
  simp only [he,Matrix.diagonal_one]

theorem gauge_rev (s : M → ℝ) : gauge (-s) * gauge s = 1 :=
  mul_eq_one_comm.mp (gauge_cancel s)

def tilt (s : M → ℝ) (X : Op M) := gauge s * X * gauge (-s)

theorem tilt_one (s : M → ℝ) : tilt s 1 = 1 := by rw [tilt,mul_one,gauge_cancel]

theorem tilt_mul (s : M → ℝ) (X Y : Op M) : tilt s (X*Y) = tilt s X * tilt s Y := by
  simp only [tilt,mul_assoc]
  rw [← mul_assoc (gauge (-s)),gauge_rev,one_mul]

theorem tilt_up (s : M → ℝ) (i : M) :
    tilt s (c o i true) = (Real.exp (s i):ℂ) • c o i true := by
  have h : c o i false * gauge s = (Real.exp (s i):ℂ) • (gauge s * c o i false) :=
    down_D ..
  have hh := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,
    gauge_adj,c_adj,Complex.star_def,Complex.conj_ofReal,Bool.not_false] at hh
  rw [tilt,hh,Matrix.smul_mul,mul_assoc,gauge_cancel,mul_one]

theorem tilt_down (s : M → ℝ) (i : M) :
    tilt s (c o i false) = (Real.exp (-s i):ℂ) • c o i false := by
  have h := congrArg Matrix.conjTranspose (tilt_up o (-s) i)
  simpa only [tilt,Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,gauge_adj,
    c_adj,Bool.not_true,Complex.star_def,Complex.conj_ofReal,Pi.neg_apply,neg_neg,mul_assoc] using h

theorem tilt_add (s : M → ℝ) (X Y : Op M) : tilt s (X+Y) = tilt s X + tilt s Y := by
  simp only [tilt,mul_add,add_mul]

theorem tilt_sub (s : M → ℝ) (X Y : Op M) : tilt s (X-Y) = tilt s X - tilt s Y := by
  simp only [tilt,mul_sub,sub_mul]

theorem tilt_neg (s : M → ℝ) (X : Op M) : tilt s (-X) = -tilt s X := by
  simp only [tilt,mul_neg,neg_mul]

theorem tilt_smul (s : M → ℝ) (z : ℂ) (X : Op M) : tilt s (z • X) = z • tilt s X := by
  simp only [tilt,Matrix.mul_smul,Matrix.smul_mul]

theorem tilt_sum {ι : Type} (s : M → ℝ) (a : Finset ι) (h : ι → Op M) :
    tilt s (∑ i ∈ a, h i) = ∑ i ∈ a, tilt s (h i) := by
  simp only [tilt,Finset.mul_sum,Finset.sum_mul]

end Transverse
end Hubbard

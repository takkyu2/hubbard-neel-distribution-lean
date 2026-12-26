module

public import Hubbard.LegField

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

theorem conversion_down (Λ : Electron.Lattice M) (i : M) :
    act (conversion Λ) (cp (c τ i false)) = (Λ.sign i:ℂ) • minus ω i := by
  rw [conversion,act_comp,destring_delta,shiba_pair]

theorem conversion_up (Λ : Electron.Lattice M) (i : M) :
    act (conversion Λ) (cp (c τ i true)) = (Λ.sign i:ℂ) • plus ω i := by
  rw [conversion,act_comp,destring_delta_adj,act_adj,shiba_pair,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,adj_minus]

def transverse (Λ : Electron.Lattice M) (f : M → ℝ) (a b : ℝ) :=
  ∑ i, (((a*f i:ℝ) : ℂ) • ((Λ.sign i:ℂ) • plus ω i) +
    ((b*f i:ℝ) : ℂ) • ((Λ.sign i:ℂ) • minus ω i))

theorem conversion_drive (Λ : Electron.Lattice M) (f : M → ℝ) (a b : ℝ) :
    act (conversion Λ) (drive τ f a b) = transverse Λ f a b := by
  simp only [drive,transverse,act_sum,act_smul,act_add,conversion_up,conversion_down]

def physical (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (a b c d : ℝ) :=
  -centered Λ ω r u + longitudinal v + transverse Λ f a b + transverse Λ g c d

theorem conversion_rectangle (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (a b c d : ℝ) :
    act (conversion Λ) (rectangle τ (background Λ r u v) f g a b c d) =
      physical Λ r u v f g a b c d := by
  simp only [physical,rectangle,act_add,conversion_drive,conversion_background]

theorem transverse_adj (Λ : Electron.Lattice M) (f : M → ℝ) (a b : ℝ) :
    (transverse Λ f a b)ᴴ = transverse Λ f b a := by
  simp only [transverse,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,adj_plus,adj_minus,add_comm]

theorem centered_adj (Λ : Electron.Lattice M) (r u : ℝ) :
    (centered Λ ω r u)ᴴ = centered Λ ω r u := by
  rw [← act_legs,← act_adj,(legs_adj ..).eq]

theorem long_adj (v : M → ℝ) : (longitudinal v)ᴴ = longitudinal v := by
  simp only [longitudinal,sz,Matrix.conjTranspose_sum,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,n_adj,
    Complex.star_def,Complex.conj_ofReal,map_ofNat,map_div₀,map_one]

theorem physical_adj (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (a b c d : ℝ) :
    (physical Λ r u v f g a b c d)ᴴ = physical Λ r u v f g b a d c := by
  simp only [physical,Matrix.conjTranspose_add,Matrix.conjTranspose_neg,centered_adj,
    long_adj,transverse_adj]

theorem physical_hermitian (Λ : Electron.Lattice M) (r u : ℝ) (v f g : M → ℝ) (a b : ℝ) :
    (physical Λ r u v f g a a b b).IsHermitian := physical_adj ..

end Transverse
end Hubbard

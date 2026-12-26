module

public import Hubbard.ParityString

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

theorem leg_bilinear (i j : M) :
    legsum (E i j) = bilinear ω i true j true + bilinear ω i false j false := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  apply coeff_injective
  rw [legsum_apply,Matrix.add_mulVec,coeff_add,coeff_bilinear_up,coeff_bilinear_dn,
    E_adj,E_transpose]

theorem leg_density (i : M) : legsum (density i) = n ω i true + n ω i false :=
  leg_bilinear i i

theorem leg_link (i j : M) :
    legsum (E i j) + legsum (E j i) = ∑ b, link ω i j b := by
  rw [leg_bilinear,leg_bilinear,Fintype.sum_bool,link,link]
  abel

theorem leg_double (i : M) : cp (density i) = n ω i true * n ω i false :=
  cp_pin_up i

theorem destring_spin (i j : M) :
    act (destring M) (legsum (E i j)) = legsum (E i j) := by
  rw [legsum,act_add,destring_pair,destring_pair,string_E,string_gate.one]

theorem destring_double (i : M) :
    act (destring M) (cp (density i)) = cp (density i) := by
  rw [density,← twoLeg_self,destring_pair,string_E]

def bare (Λ : Electron.Lattice M) (r u : ℝ) :=
  (∑ i, ∑ b, ((r:ℂ) • legsum (E i (Λ.next i b)) + (r:ℂ) • legsum (E (Λ.next i b) i))) +
  (∑ i : M, (u:ℂ) • cp (density i)) +
  (∑ i : M, ((-u/2:ℝ) : ℂ) • legsum (density i))

def background (Λ : Electron.Lattice M) (r u : ℝ) (v : M → ℝ) :=
  bare Λ r u + ∑ i, (v i:ℂ) • legsum (density i)

theorem approx_bare (Λ : Electron.Lattice M) (r : ℝ) (hu : 0 ≤ u) :
    Approx τ (bare Λ r u) := by
  unfold bare
  refine Approx.add (Approx.add ?_ ?_) ?_
  · apply Approx.sum
    intro i _
    apply Approx.sum
    intro b _
    exact (approx_hop τ i (Λ.next i b) r).add (approx_hop τ (Λ.next i b) i r)
  · exact Approx.sum _ _ fun i _ => approx_charge τ i hu
  exact Approx.sum _ _ fun i _ => approx_hop τ i i _

theorem approx_background (Λ : Electron.Lattice M) (r : ℝ) (hu : 0 ≤ u) (v : M → ℝ) :
    Approx τ (background Λ r u v) :=
  (approx_bare Λ r hu).add (Approx.sum _ _ fun i _ => approx_hop τ i i _)

theorem bare_legs (Λ : Electron.Lattice M) (r u : ℝ) : bare Λ r u = -legs Λ ω r u := by
  simp only [bare,← smul_add,leg_link,leg_density,leg_double,← Finset.smul_sum,
    Finset.sum_add_distrib,legs,H,hopping,doublons,N,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_ofNat]
  module

def conversion (Λ : Electron.Lattice M) := destring M * shiba Λ ω

theorem conversion_gate (Λ : Electron.Lattice M) : IsGate (conversion Λ) :=
  destring_gate.mul (shiba_gate ..)

theorem destring_bare (Λ : Electron.Lattice M) (r u : ℝ) :
    act (destring M) (bare Λ r u) = bare Λ r u := by
  have hd (i : M) : act (destring M) (legsum (density i)) = legsum (density i) :=
    destring_spin ..
  simp only [bare,act_add,act_sum,act_smul,destring_spin,destring_double,hd]

theorem conversion_bare (Λ : Electron.Lattice M) (r u : ℝ) :
    act (conversion Λ) (bare Λ r u) = -centered Λ ω r u := by
  rw [conversion,act_comp,destring_bare,bare_legs,← act_legs]
  simp [act]

theorem conversion_density (Λ : Electron.Lattice M) (i : M) :
    act (conversion Λ) (legsum (density i)) = 1 + (2:ℂ) • sz ω i := by
  rw [conversion,act_comp,show act (destring M) (legsum (density i)) = legsum (density i)
    from destring_spin i i,leg_density,act_add,shiba_n_up,shiba_n_dn,sz]
  module

def longitudinal (v : M → ℝ) := ∑ i, (v i:ℂ) • (1 + (2:ℂ) • sz ω i)

theorem conversion_background (Λ : Electron.Lattice M) (r u : ℝ) (v : M → ℝ) :
    act (conversion Λ) (background Λ r u v) = -centered Λ ω r u + longitudinal v := by
  simp only [background,act_add,conversion_bare,act_sum,act_smul,conversion_density,longitudinal]

end Transverse
end Hubbard

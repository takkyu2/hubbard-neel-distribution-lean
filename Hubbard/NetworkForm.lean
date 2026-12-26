module

public import Hubbard.LocalPeak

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

theorem peak_translate {c : ℝ} (h : Peak F p) : Peak (F+(c:ℂ) • 1) (p+c) := by
  obtain ⟨hp,ψ,hn,he⟩ := h
  refine ⟨?_,ψ,hn,?_⟩
  · rw [Complex.coe_smul,add_smul,show
      p • 1 + c • (1:Operator M) - (F+c • 1) = p • 1 - F by abel]
    exact hp
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,he,Complex.ofReal_add,add_smul]

theorem network_peak (Λ : Electron.Lattice M) (u : ℝ) (K : Edge M → Bool → ℝ)
    (v a : M → ℝ) :
    Peak (network Λ u K v a) (pressure (network Λ u K v a)) :=
  peak_pressure (network_adj ..)

theorem centered_form (Λ : Electron.Lattice M) (r u : ℝ) :
    -centered Λ ω r u = (∑ e, corridor Λ (fun _ _ => r) e) -
      (∑ i : M, ((u/2 : ℝ):ℂ) • bad i) := by
  rw [← Finset.smul_sum,sum_bad ω]
  simp only [centered,H,corridor,← Finset.smul_sum,Fintype.sum_prod_type,tip,hopping,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  module

def offset (v : M → ℝ) : Operator M := ((∑ i, v i:ℝ):ℂ) • 1

theorem long_sum (v : M → ℝ) :
    longitudinal v = offset v + ∑ i, (v i:ℂ) • Zsite i := by
  simp only [longitudinal,offset,Zeq,smul_add,Finset.sum_add_distrib,
    Complex.ofReal_sum,Finset.sum_smul]

theorem field_sum (f : M → ℝ) (x : ℝ) :
    transverse Λ f x x = ∑ i, ((x*f i : ℝ):ℂ) • Xsite Λ i := by
  simp only [transverse,Xeq,smul_add]

def signal (f g : M → ℝ) (x y : ℝ) : M → ℝ := fun i => x*f i + y*g i

theorem physical_network (r u : ℝ) (v f g : M → ℝ) (x y : ℝ) :
    physical Λ r u v f g x x y y =
      network Λ u (fun _ _ => r) v (signal f g x y) + offset v := by
  simp only [physical,centered_form,long_sum,field_sum,network,energyAt,signal,
    Complex.ofReal_add,add_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  abel

def raised (r : ℝ) (s : M → ℝ) (e : Edge M) (b : Bool) :=
  if b then r * Real.cosh (s e.1 - s (tip Λ e)) else r

theorem corridor_raised (r : ℝ) (s : M → ℝ) (e : Edge M) :
    corridor Λ (raised Λ r s) e = corridor Λ (fun _ _ => r) e +
      ((r*(Real.cosh (s e.1 - s (tip Λ e)) - 1) : ℝ):ℂ) • link ω e.1 (tip Λ e) true := by
  simp only [corridor,raised,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem network_raised (r u : ℝ) (s v a : M → ℝ) :
    network Λ u (raised Λ r s) v a =
      network Λ u (fun _ _ => r) v a + bend Λ r s := by
  simp only [network,corridor_raised,Finset.sum_add_distrib,bend,Fintype.sum_prod_type,tip]
  abel

theorem bent_network (r u : ℝ) (v f g s : M → ℝ) :
    bent Λ r u v f g s =
      network Λ u (raised Λ r s) v (signal f g 1 1) + offset v := by
  rw [bent,physical_network,network_raised,add_right_comm]

theorem level_eq (r u : ℝ) (v f g : M → ℝ) (x y : ℝ) :
    level Λ r u v f g x y =
      pressure (network Λ u (fun _ _ => r) v (signal f g x y)) + ∑ i, v i := by
  refine (peak_pressure (physical_hermitian ..)).unique ?_
  rw [physical_network]
  exact peak_translate (network_peak ..)

theorem pressure_bent (r u : ℝ) (v f g s : M → ℝ) :
    pressure (bent Λ r u v f g s) =
      pressure (network Λ u (raised Λ r s) v (signal f g 1 1)) + ∑ i, v i := by
  apply (peak_pressure (bent_hermitian ..)).unique
  rw [bent_network]
  exact peak_translate (network_peak ..)

end Transverse
end Hubbard

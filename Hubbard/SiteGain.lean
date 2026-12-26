module

public import Hubbard.BeamVariance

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

variable (Λ : Electron.Lattice M) (u : ℝ) (K : Edge M → Bool → ℝ) (v a : M → ℝ)

def corridor (e : Edge M) :=
  ∑ d, (K e d:ℂ) • link ω e.1 (tip Λ e) d

def energyAt (i : M) :=
  (v i:ℂ) • Zsite i + (a i:ℂ) • Xsite Λ i - ((u/2 : ℝ) : ℂ) • bad i

def network := (∑ e, corridor Λ K e) + ∑ i, energyAt Λ u v a i

def incident (i : M) :=
  ∑ e, if i = e.1 ∨ i = tip Λ e then corridor Λ K e else 0

theorem network_adj : (network Λ u K v a).IsHermitian := by
  simp only [Matrix.IsHermitian,network,corridor,energyAt,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,link_adj,Xadj,Zadj,bad_adj]

theorem reset_corridor (i : M) (e : Edge M) :
    corridor Λ K e - resetAt Λ i (corridor Λ K e) =
      if i = e.1 ∨ i = tip Λ e then corridor Λ K e else 0 := by
  have ht : e.1 ≠ tip Λ e := Λ.ne e.1 e.2
  simp only [corridor,map_sum,map_smul,reset_link Λ i ht]
  split <;> simp_all

theorem reset_onsite (i j : M) :
    energyAt Λ u v a j - resetAt Λ i (energyAt Λ u v a j) =
      if i = j then energyAt Λ u v a j - (a j:ℂ) • 1 else 0 := by
  simp only [energyAt,map_add,map_sub,map_smul,reset_site_Z,reset_site_X,reset_bad]
  split <;> simp_all

theorem reset_network (i : M) :
    network Λ u K v a - resetAt Λ i (network Λ u K v a) =
      incident Λ K i + (energyAt Λ u v a i - (a i:ℂ) • 1) := by
  rw [network,map_add,map_sum,map_sum,add_sub_add_comm,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp only [reset_corridor,reset_onsite,Finset.sum_ite_eq,Finset.mem_univ,ite_true,incident]

theorem site_gain {p : ℝ} {ψ : Ket M} (h : Peak (network Λ u K v a) p)
    (hn : mass ψ = 1) (he : (ev ψ (network Λ u K v a)).re = p) (i : M) :
    u/2 * (ev ψ (bad i)).re + a i * (1-(ev ψ (Xsite Λ i)).re) ≤
      v i * (ev ψ (Zsite i)).re + (ev ψ (incident Λ K i)).re := by
  have hh := reset_peak Λ h i hn he
  rw [reset_network,energyAt] at hh
  simp only [ev_add,ev_sub,ev_smul,ev_one,hn,Complex.sub_re,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re] at hh
  linarith

end Transverse
end Hubbard

module

public import Hubbard.Lieb

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

namespace Reflection
open scoped ComplexOrder
variable {ι X : Type} [Fintype ι] [Fintype X] {K W : Mat ι} {D : X → Mat ι}
  {u e : ℝ} {s : ι → Prop}

/-- A nonempty lowest eigenspace contains a nonzero positive matrix,
even when the one-leg dynamics is reducible. -/
theorem Minimum.has_positive (h : Minimum s K D u e)
    (hs : Within s W) (he : residual K D u e W = 0) (hn : W ≠ 0) :
    ∃ A : Mat ι, A.PosSemidef ∧ A ≠ 0 ∧ Within s A ∧ residual K D u e A = 0 := by
  by_contra! hh
  have hz (A : Mat ι) (hA : Within s A) (he' : residual K D u e A = 0) : A + Aᴴ = 0 := by
    obtain ⟨B,C,hB,hC,hx,_,hb,hc,hr,ht⟩ := h.split
      (show (A + Aᴴ).IsHermitian by simp [Matrix.IsHermitian,add_comm]) (hA.add hA.adj)
      (by rw [residual_add,he',h.adjoint he',add_zero])
    have h₁ : B = 0 := by_contra fun hn' => hh B hB hn' hb hr
    have h₂ : C = 0 := by_contra fun hn' => hh C hC hn' hc ht
    rw [hx,h₁,h₂,sub_zero]
  have hr := hz W hs he
  have hc := hz (Complex.I • W) (hs.smul _) (by rw [residual_smul,he,smul_zero])
  have had : Wᴴ = -W := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hr)
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,had,neg_smul,smul_neg,
    neg_neg,← add_smul,smul_eq_zero] at hc
  exact hn (hc.resolve_left (by intro hh; have := congrArg Complex.im hh; norm_num at this))

end Reflection
end Hubbard

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder
open Reflection

/-- Lowest Rayleigh value on all of Fock space. -/
theorem bottom {M : Type} [Fintype M] {A : Op M} (ha : A.IsHermitian) :
    ∃ (e : ℝ) (ψ : Wave M), mass ψ = 1 ∧
      (A - (e:ℂ) • 1).PosSemidef ∧ (A - (e:ℂ) • 1) *ᵥ ψ = 0 := by
  have hn : {ψ : Wave M | mass ψ = 1}.Nonempty := by
    refine ⟨Pi.single (fun _ => false) 1,?_⟩
    change mass _ = 1
    simp [mass,Pi.single_apply,apply_ite (fun z : ℂ => ‖z‖),ite_pow]
  have hc : Continuous fun ψ => (ev ψ A).re := Complex.continuous_re.comp (continuous_ev _)
  obtain ⟨ψ,hψ,hm⟩ := (unit_compact M).exists_isMinOn hn hc.continuousOn
  change mass ψ = 1 at hψ
  let e := (ev ψ A).re
  have hq (φ : Wave M) : e * mass φ ≤ (ev φ A).re := by
    by_cases h0 : φ = 0
    · subst φ; simp [mass_zero_wave,ev]
    obtain ⟨z,hz⟩ := normalize_wave φ (mass_pos h0)
    have he : e ≤ (ev (z • φ) A).re := hm hz
    have hp := mul_le_mul_of_nonneg_right he (mass_nonneg φ)
    rw [mass_smul] at hz
    rw [ev_scale,Complex.smul_re,smul_eq_mul,mul_right_comm _ _ (mass φ),hz,one_mul] at hp
    exact hp
  have hp : (A - (e:ℂ) • 1).PosSemidef := by
    simpa only [Matrix.conjTranspose_one,one_mul,mul_one] using
      (eigen_hermitian ha e 1 (by simpa only [Matrix.one_mulVec] using hq))
  refine ⟨e,ψ,hψ,hp,(quadratic_kernel hp).mp ?_⟩
  rw [ev_sub,ev_smul,ev_one,hψ,Complex.ofReal_one,mul_one,Complex.sub_re,Complex.ofReal_re]
  exact sub_self _

variable (G : Lattice X) (o : Ordering X) (t u : ℝ)

/-- Particle-hole symmetric repulsive Hamiltonian, agreeing with H at half filling. -/
def centered : Operator X :=
  H G o t u - ((u:ℂ)/2) • (N o true + N o false - size X • 1)

/-- Conjugate by the down-spin particle-hole gate, with no sector restriction. -/
def legs : Operator X :=
  H G o t (-u) + ((u:ℂ)/2) • (N o true + N o false)

theorem act_legs :
    act (shiba G o) (legs G o t u) = centered G o t u := by
  rw [legs,act_add,shiba_H,act_smul,shiba_N,centered]
  module

theorem legs_adj : (legs G o t u).IsHermitian := by
  simp only [Matrix.IsHermitian,legs,Matrix.conjTranspose_add,H_adj G o t (-u),
    Matrix.conjTranspose_smul,Complex.star_def,map_div₀,Complex.conj_ofReal,map_ofNat,
    N_diag]
  simp

def oneLeg : Op X := kinetic G t + ((u:ℂ)/2) • ∑ i : X, density i

theorem oneLeg_adj : (oneLeg G t u).IsHermitian := by
  simp only [Matrix.IsHermitian,oneLeg,Matrix.conjTranspose_add,(kinetic_adj G t).eq,
    Matrix.conjTranspose_smul,Complex.star_def,map_div₀,Complex.conj_ofReal,map_ofNat,
    Matrix.conjTranspose_sum,density,E_adj]


theorem coeff_legs (e : ℝ) (ψ : Ket X) :
    coeff ((legs G (spinOrder X) t u - (e:ℂ) • 1) *ᵥ ψ) =
      residual (oneLeg G t u) density u e (coeff ψ) := by
  have hu : coeff (N (spinOrder X) true *ᵥ ψ) = (∑ i : X, density i) * coeff ψ := by
    simp only [N,n,Matrix.sum_mulVec,coeff_sum,coeff_bilinear_up,Finset.sum_mul,density]
  have hd : coeff (N (spinOrder X) false *ᵥ ψ) = coeff ψ * (∑ i : X, density i) := by
    simp only [N,n,Matrix.sum_mulVec,coeff_sum,coeff_bilinear_dn,Finset.mul_sum,density,E_transpose]
  simp only [legs,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    coeff_add,coeff_sub,coeff_smul,hu,hd]
  have h := coeff_residual G t u e ψ
  rw [coeff_sub,coeff_smul] at h
  rw [add_sub_right_comm,h]
  simp only [Reflection.residual,oneLeg,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add]
  abel

theorem legs_trace (e : ℝ) (A : Op X) :
    (Aᴴ * residual (oneLeg G t u) density u e A).trace =
      ev (ket A) (legs G (spinOrder X) t u - (e:ℂ) • 1) := by
  have h := coeff_inner (ket A) ((legs G (spinOrder X) t u - (e:ℂ) • 1) *ᵥ ket A)
  rw [coeff_legs,coeff_ket] at h
  exact h

variable {G t u}

theorem minimum_legs (hu : 0 < u) {e : ℝ}
    (h : (legs G (spinOrder X) t u - (e:ℂ) • 1).PosSemidef) :
    Minimum (fun _ => True) (oneLeg G t u) density u e := by
  refine ⟨oneLeg_adj ..,fun i => E_adj i i,hu,fun A _ => ?_,fun A _ ha => ?_⟩
  · rw [legs_trace]
    exact h.re_dotProduct_nonneg _
  rw [legs_trace,quadratic_kernel h] at ha
  have he := congrArg coeff ha
  rwa [coeff_legs,coeff_zero,coeff_ket] at he


theorem bottom_legs (G : Lattice X) (t : ℝ) (hu : 0 < u) :
    ∃ (e : ℝ) (A : Op X), A.PosSemidef ∧ A ≠ 0 ∧
      (legs G (spinOrder X) t u - (e:ℂ) • 1).PosSemidef ∧
      legs G (spinOrder X) t u *ᵥ ket A = (e:ℂ) • ket A := by
  obtain ⟨e,ψ,hψ,hp,hz⟩ := bottom (legs_adj G (spinOrder X) t u)
  have hk := congrArg coeff hz
  rw [coeff_legs,coeff_zero] at hk
  have hn : coeff ψ ≠ 0 := by
    intro h
    have ha : ψ = 0 := coeff_injective (h.trans coeff_zero.symm)
    rw [ha,mass_zero_wave] at hψ
    exact zero_ne_one hψ
  obtain ⟨A,ha,hne,_,he⟩ := (minimum_legs hu hp).has_positive (fun _ _ _ => ⟨trivial,trivial⟩) hk hn
  refine ⟨e,A,ha,hne,hp,?_⟩
  apply sub_eq_zero.mp
  apply coeff_injective
  rw [coeff_zero]
  have h := coeff_legs G t u e (ket A)
  rw [coeff_ket,he,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h
  exact h

end Hubbard.Electron

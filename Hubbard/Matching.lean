module

public import Hubbard.Irreducible

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

/-- Any matching between the two sublattices suffices for the test vector. -/
structure Matching (G : Lattice X) where
  partner : X ≃ X
  invol : ∀ i, partner (partner i) = i
  neg : ∀ i, G.sign (partner i) = -G.sign i

def squareMatching {L : ℕ} (he : Even (L+3)) : Matching (squareBox he) := by
  let d := project L (step false)
  let p (i : Site L) := if Torus.sign i = 1 then i+d else i-d
  have hs (i : Site L) : Torus.sign (p i) = -Torus.sign i := by
    dsimp [p]
    split
    · exact Torus.sign_step he _ _
    have hh := Torus.sign_step he (i-d) false
    rw [show project L (step false) = d from rfl,sub_add_cancel] at hh
    rw [hh,neg_neg]
  have hi (i : Site L) : p (p i) = i := by
    change (if Torus.sign (p i) = 1 then p i+d else p i-d) = i
    rw [hs]
    rcases mul_self_eq_one_iff.mp (Torus.sign_sq i) with ha|ha <;> norm_num [p,ha]
  exact ⟨⟨p,p,hi,hi⟩,hi,hs⟩

namespace Matching

variable {G : Lattice X} (m : Matching G)

def Pairs (σ : Config X) : Prop := ∀ i, σ (m.partner i) = !σ i
def weight (σ : Config X) : ℝ := if m.Pairs σ then 1 else 0

omit [Fintype X] in
theorem ne (i : X) : m.partner i ≠ i := by
  intro he
  have hh := m.neg i
  rw [he] at hh
  nlinarith [G.unit i]

omit [Fintype X] in
theorem nonneg (σ : Config X) : 0 ≤ m.weight σ := by unfold weight; split <;> norm_num

theorem cardinal {σ : Config X} (h : m.Pairs σ) : number σ + number σ = Fintype.card X := by
  have he := m.partner.sum_comp (fun i => if σ i then 1 else (0:ℕ))
  unfold number
  conv_lhs => lhs; rw [← he]
  rw [← Finset.sum_add_distrib]
  have hf (i : X) : (if σ (m.partner i) then 1 else (0:ℕ)) + (if σ i then 1 else 0) = 1 := by
    rw [h i]
    cases σ i <;> rfl
  simp only [hf,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]

theorem positive : ∃ σ, allowed σ ∧ 0 < m.weight σ := by
  let σ : Config X := fun i => decide (G.sign i = 1)
  have hp : m.Pairs σ := by
    intro i
    rcases mul_self_eq_one_iff.mp (G.unit i) with ha|ha <;> norm_num [σ,m.neg,ha]
  exact ⟨σ,by rw [allowed,← m.cardinal hp]; omega,by simp [weight,hp]⟩

end Matching

namespace Matching
variable {G : Lattice X} (m : Matching G)

def flip (i : X) : Config X ≃ Config X where
  toFun σ := σ ∘ Equiv.swap i (m.partner i)
  invFun σ := σ ∘ Equiv.swap i (m.partner i)
  left_inv σ := by funext j; simp
  right_inv σ := by funext j; simp

omit [Fintype X] in section

theorem flip_apply (i : X) (σ : Config X) (j : X) :
    m.flip i σ j = σ (Equiv.swap i (m.partner i) j) := rfl

theorem flip_commute (i j : X) :
    Equiv.swap i (m.partner i) (m.partner j) = m.partner (Equiv.swap i (m.partner i) j) := by
  by_cases h : j = i
  · subst j; simp [m.invol]
  by_cases h' : j = m.partner i
  · subst j; simp [m.invol]
  have hn : m.partner j ≠ i := fun h0 => h' (by rw [← h0,m.invol])
  rw [Equiv.swap_apply_of_ne_of_ne hn (m.partner.injective.ne h),
      Equiv.swap_apply_of_ne_of_ne h h']

theorem flip_pairs (i : X) {σ : Config X} (h : m.Pairs σ) : m.Pairs (m.flip i σ) := by
  intro j
  rw [flip_apply,flip_apply,flip_commute,h]

theorem flip_weight (i : X) (σ : Config X) : m.weight (m.flip i σ) = m.weight σ := by
  have he : m.Pairs (m.flip i σ) ↔ m.Pairs σ := by
    refine ⟨fun h => ?_,m.flip_pairs i⟩
    have h' := m.flip_pairs i h
    have hh : m.flip i (m.flip i σ) = σ := (m.flip i).left_inv σ
    rwa [hh] at h'
  simp only [weight,he]

theorem flip_update (i : X) {σ : Config X} (h : m.Pairs σ) (hi : σ i = false) :
    Function.update (m.flip i σ) (m.partner i) true = Function.update σ i true := by
  funext j
  by_cases hj : j = i
  · subst j; simp [Function.update_of_ne (m.ne i).symm,flip_apply,h i,hi]
  by_cases hj' : j = m.partner i
  · subst j; simp [Function.update_of_ne (m.ne i),h i,hi]
  rw [Function.update_of_ne hj',Function.update_of_ne hj,flip_apply,
    Equiv.swap_apply_of_ne_of_ne hj hj']

end

theorem flip_parity (i : X) (σ : Config X) : parity (m.flip i σ) = parity σ :=
  Equiv.prod_comp (Equiv.swap i (m.partner i)) (fun j => if σ j then (-1:ℂ) else 1)

end Matching

open Reflection

theorem delta_diag (i : X) (σ : Config X) (ψ : Ket X) :
    (Delta (spinOrder X) i *ᵥ ψ) (duo σ σ) =
      if σ i = false then parity σ * coeff ψ (Function.update σ i true) (Function.update σ i true)
      else 0 := by
  rw [Delta,destroy,destroy,← Matrix.mulVec_mulVec,c_action,phase_dn,duo_dn,c_action,phase_up,duo_up]
  change (if σ i = false then parity σ * wavePhase (before (order X) i) σ *
    (if σ i = false then wavePhase (before (order X) i) σ * _ else 0) else 0) = _
  split
  · rw [mul_assoc,← mul_assoc (wavePhase _ _),
      (before_sign (order X) i).wave σ,one_mul]
    rfl
  rfl

theorem minus_diag (i : X) (σ : Config X) (ψ : Ket X) :
    (minus (spinOrder X) i *ᵥ ψ) (duo σ σ) = 0 := by
  rw [minus,bilinear,create,destroy,← Matrix.mulVec_mulVec,c_action,duo_dn,c_action]
  cases h : σ i <;> simp [duo,h]

theorem test_minus (w : Config X → ℝ) (ψ : Ket X) :
    test w (coeff (TotalMinus (spinOrder X) *ᵥ ψ)) = 0 := by
  simp only [test,coeff_apply,TotalMinus,Matrix.sum_mulVec,Finset.sum_apply,minus_diag,
    Finset.sum_const_zero,mul_zero]

def etaMinus (G : Lattice X) (o : Ordering X) : Operator X := ∑ i, (G.sign i:ℂ) • Delta o i

namespace Matching
variable {G : Lattice X} (m : Matching G)

def term (ψ : Ket X) (i : X) (σ : Config X) :=
  (m.weight σ:ℂ) * ((G.sign i:ℂ) * (Delta (spinOrder X) i *ᵥ ψ) (duo σ σ))

theorem term_flip (ψ : Ket X) (i : X) (σ : Config X) :
    m.term ψ (m.partner i) (m.flip i σ) = -m.term ψ i σ := by
  unfold term
  rw [m.flip_weight,m.neg,delta_diag,delta_diag,m.flip_parity]
  by_cases hp : m.Pairs σ
  · have hs : m.flip i σ (m.partner i) = σ i := by rw [flip_apply,Equiv.swap_apply_right]
    rw [hs]
    cases hi : σ i
    · simp [m.flip_update i hp hi]
    simp
  simp [weight,hp]

/-- The matched diagonal trial singlet detects every attractive ground matrix
and annihilates the range of the staggered pair annihilator. -/
theorem test_eta (ψ : Ket X) : test m.weight (coeff (etaMinus G (spinOrder X) *ᵥ ψ)) = 0 := by
  have he : test m.weight (coeff (etaMinus G (spinOrder X) *ᵥ ψ)) = ∑ i, ∑ σ, m.term ψ i σ := by
    simp only [test,coeff_apply,etaMinus,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum,term]
    rw [Finset.sum_comm]
  rw [he]
  have hp (i : X) : ∑ σ, m.term ψ (m.partner i) σ = -(∑ σ, m.term ψ i σ) := by
    rw [← (m.flip i).sum_comp (m.term ψ (m.partner i)),← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => m.term_flip ψ i σ
  have hh := m.partner.sum_comp (fun i => ∑ σ, m.term ψ i σ)
  simp only [hp,Finset.sum_neg_distrib] at hh
  exact neg_eq_self.mp hh

end Matching

end Hubbard.Electron

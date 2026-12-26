module

public import Hubbard.FlagEnvelope
public import Hubbard.TiltBound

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

variable {Y₀ : ι → Finset X} {a₀ : ι → ℝ} {l : ι → Config X → ℝ} {B₀ H₀ : ℝ}

theorem wave_wave (f g : Config X → ℝ) :
    D.wave (D.wave v f) g = D.wave v (fun p => g p * f p) := by
  rw [wave,wave,wave,Matrix.mulVec_mulVec,diag_mul]

theorem amplitude_wave (f : Config X → ℝ) (p : Config X) :
    D.amplitude (D.wave v f) p ^ 2 = f p ^ 2 * D.amplitude v p ^ 2 := by
  rw [amplitude_sq,D.element_wave,pow_two,D.amplitude_sq]

theorem amplitude_tilt (s : Config X → ℝ) (p : Config X) :
    D.amplitude (D.tilt v s) p ^ 2 = Real.exp (s p) * D.amplitude v p ^ 2 := by
  rw [tilt,D.amplitude_wave,halfWeight,← Real.exp_nat_mul,
    show (↑(2:ℕ):ℝ)*(s p/2) = s p by push_cast;ring]

theorem mass_tilt (s : Config X → ℝ) :
    mass (D.tilt v s) = ∑ p, Real.exp (s p) * D.amplitude v p ^ 2 := by
  rw [← D.amplitude_sum];simp only [amplitude_tilt]

theorem mass_family {σ : ι → Config X → ℝ} (h : ∀ p, ∑ a, σ a p^2 = 1) :
    (∑ a, mass (D.wave v (σ a))) = mass v := by
  simp only [D.mass_wave]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,h,one_mul,amplitude_sum]

theorem centered_value (h : Half o v) (G : Lattice X) (t u e : ℝ) :
    E G o t u e v = energy G o t u v - e * mass v := by
  rw [E,Current.shifted,ev_sub,ev_smul,ev_one,Complex.sub_re,← Complex.ofReal_mul,
    Complex.ofReal_re]
  unfold ev
  rw [centered_half G t u h]
  rfl

def multiplier (s : Config X → ℝ) (l : ι → Config X → ℝ) (r : Config ι) (p : Config X) :=
  flags l r p * halfWeight s p

theorem multiplier_mass (s : Config X → ℝ) (l : ι → Config X → ℝ) :
    ∑ r, mass (D.wave v (multiplier s l r)) =
      ∑ p, Real.exp (s p) * D.amplitude v p ^ 2 := by
  have he (r) : D.wave v (multiplier s l r) = D.wave (D.tilt v s) (flags l r) :=
    (D.wave_wave v (halfWeight s) (flags l r)).symm
  simp only [he]
  exact (D.mass_family (D.tilt v s) (flags_norm l)).trans (D.mass_tilt v s)

variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {S : Finset (Site L)} {φ : Ket (Site L)} {s : Config (Site L) → ℝ} {b : ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

theorem tilted_flags (D : Frame (spinOrder (Site L))) (hu : 0 < u)
    (h : Ground Λ Ω t u φ) (hs : Oscillation Λ S s b) (hb : 0 ≤ b) (hb' : b ≤ 1)
    {Y : ι → Finset (Site L)} {l : ι → Config (Site L) → ℝ}
    (hf : Budget Λ Y a₀ l B₀ H₀) :
    let F r := D.wave φ (multiplier s l r)
    (∀ r, Half Ω (F r)) ∧
    ∑ r, (energy Λ Ω t u (F r) - energy Λ Ω t u φ * mass (F r)) ≤
      (t^2/u) * (∑ p, (16384*b^2*S.card + penalty B₀ H₀ * bill Y a₀ l p) *
        (Real.exp (s p) * D.amplitude φ p ^ 2)) := by
  have hv r := D.half φ (multiplier s l r) h.2.1
  refine ⟨hv,?_⟩
  have ht := D.localize_flags (φ:=D.tilt φ s) (h.centered_psd hu) hu hf
  have hu' := add_le_add (mul_le_mul_of_nonneg_left
    (D.tilt_bound hu (h.centered_psd hu) h.centered_eq
      hs hb hb') (by norm_num : (0:ℝ) ≤ 2)) (le_refl (penalty B₀ H₀ * (t^2/u) *
        (∑ p, bill Y a₀ l p * D.amplitude (D.tilt φ s) p ^ 2)))
  have hh := ht.trans hu'
  have he (r) : D.wave (D.tilt φ s) (flags l r) = D.wave φ (multiplier s l r) :=
    D.wave_wave φ (halfWeight s) (flags l r)
  simp only [he,fun r => centered_value _ (hv r),D.mass_tilt,D.amplitude_tilt] at hh
  refine hh.trans_eq ?_
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  ring

end Frame

end IMS
end Hubbard.Electron

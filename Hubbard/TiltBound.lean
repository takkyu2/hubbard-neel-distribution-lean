module

public import Hubbard.TiltChange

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

variable {L : ℕ} {he : Even (L+3)} {ω : Ordering (Site L)}
    {S : Finset (Site L)} {φ : Ket (Site L)} {s : Config (Site L) → ℝ} {b : ℝ}
local notation "Λ" => squareBox he
local notation "Ω" => spinOrder (Site L)

theorem tilt_bound (D : Frame ω) (hu : 0 < u)
    (h : (Current.shifted Λ ω t u e).PosSemidef)
    (hv : Current.shifted Λ ω t u e *ᵥ φ = 0)
    (hs : Oscillation Λ S s b) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (ev (D.tilt φ s) (Current.shifted Λ ω t u e)).re ≤
      8192*(t^2/u)*b^2*S.card*mass (D.tilt φ s) := by
  have hh := D.tilt_estimate φ hu h hv hs hb'
  have hi := mul_le_mul_of_nonneg_left (Cut.deletion he ω (D.tilt φ s) S h hu) (sq_nonneg b)
  have hn : 0 ≤ (ev (D.tilt φ s) (Current.shifted Λ ω t u e)).re :=
    h.re_dotProduct_nonneg _
  have hn' : 0 ≤ (t^2/u)*b^2*S.card*mass (D.tilt φ s) := by
    have := mass_nonneg (D.tilt φ s);positivity
  linarith only [hh,hi,mul_le_of_le_one_left hn (pow_le_one₀ hb hb' (n:=2)),hn']

/-- The unnormalized form of (22.5), at any fixed set of measurement choices. -/
theorem ground_tilt (D : Frame (spinOrder (Site L))) (hu : 0 < u)
    (h : Ground Λ Ω t u φ)
    (hs : Oscillation Λ S s b) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let F := D.tilt φ s
    Half Ω F ∧ energy Λ Ω t u F - energy Λ Ω t u φ * mass F ≤
      8192*(t^2/u)*b^2*S.card*mass F := by
  have hf := D.half φ (halfWeight s) h.2.1
  refine ⟨hf,?_⟩
  have hr := D.tilt_bound hu (h.centered_psd hu) h.centered_eq hs hb hb'
  rw [Current.shifted,ev_sub,ev_smul,ev_one,Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re] at hr
  unfold tilt at hr
  unfold ev at hr
  rw [centered_half _ _ _ hf] at hr
  exact hr

end Frame

end IMS
end Hubbard.Electron

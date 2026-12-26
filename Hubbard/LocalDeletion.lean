module

public import Hubbard.EndpointCost

@[expose] public section
noncomputable section
open Classical Filter Topology
open XY hiding single
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion Exchange Charge
namespace Cut
variable {X : Type} [Fintype X] (o : Ordering X)
    {i j k : X} {Y : Finset X} {A : Operator X} {t u e : ℝ}

variable {L : ℕ} (he : Even (L+3)) (ω : Ordering (Site L))
    (v : Ket (Site L)) (S : Finset (Site L))
local notation "Λ" => squareBox he

theorem total_fee (t u : ℝ) :
    4 * ∑ i, fee v S t u i = u/4*(∑ i ∈ S, (ev v (bad i)).re) +
      1024*(t^2/u)*S.card*mass v := by
  simp only [fee,Finset.sum_ite_mem,Finset.univ_inter,tariff,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  ring

theorem removed_le (t : ℝ) (hu : 0 < u) :
    t * (ev v (removed ω Λ S)).re ≤ u/4*(∑ i ∈ S, (ev v (bad i)).re) +
      1024*(t^2/u)*S.card*mass v := by
  rw [← total_fee v S,← endpoints he,removed,ev_sum,Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => link_price ω v S t hu ((squareBox he).ne a.1 a.2)

theorem deletion (h : (Current.shifted Λ ω t u e).PosSemidef) (hu : 0 < u) :
    u/4 * (∑ i ∈ S, (ev v (bad i)).re) ≤ (ev v (Current.shifted Λ ω t u e)).re +
      1024*(t^2/u)*S.card*mass v := by
  have hy : 0 ≤ (ev v (retained ω Λ S t u e)).re :=
    (retained_psd ω Λ h S).re_dotProduct_nonneg _
  rw [decompose ω Λ S,ev_sub,ev_add,ev_smul,ev_smul,ev_sum,
    ← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div,Complex.sub_re,Complex.add_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.re_sum]
  linarith [removed_le he ω v S t hu]

/-- Local defect estimate (22.1), tested on the whole Fock space. -/
theorem ground_deletion {ψ : Ket (Site L)} (hu : 0 < u)
    (hg : Ground Λ (spinOrder _) t u ψ) :
    u/4 * (∑ i ∈ S, (ev v (bad i)).re) ≤
      (ev v (Current.shifted Λ (spinOrder _) t u
        (energy Λ (spinOrder _) t u ψ))).re +
      1024*(t^2/u)*S.card*mass v :=
  deletion he (spinOrder _) v S (hg.centered_psd hu) hu

end Cut
end Hubbard.Electron

module

public import Hubbard.CenteredBlocks

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ} {S : Finset (Site L)}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}

def adjust (V : Finset κ) (q : κ) : ℝ := if q ∈ V then 1 else -1

theorem abs_adjust (V : Finset κ) (q : κ) : |adjust V q| = 1 := by
  unfold adjust;split <;> simp

def signedField (V : Finset κ) (H : κ → Y → ℝ) (q : κ) (w : Y) := adjust V q * H q w

theorem Centered.sign (hc : Centered U z j H) (V : Finset κ) :
    Centered U z j (signedField V H) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq w
    rw [signedField,abs_mul,abs_adjust,one_mul]
    exact hc.amp q hq w
  · intro q hq w hw
    rw [signedField,hc.outside q hq w hw,mul_zero]
  intro q hq
  simp only [signedField,← mul_sum,hc.zero q hq,mul_zero]

theorem maximize (U : Finset κ) (H : κ → Y → ℝ) (a : Mixed.V3) (r : Space Y) :
    ∃ V ∈ U.powerset, sample (assemble U (signedField V H)) a r =
      ∑ q ∈ U, |sample (H q) a r| := by
  let V := U.filter fun q => 0 ≤ sample (H q) a r
  refine ⟨V,mem_powerset.mpr (filter_subset _ U),?_⟩
  rw [sample_assemble]
  refine sum_congr rfl fun q hq => ?_
  have ht : sample (signedField V H q) a r = adjust V q * sample (H q) a r := by
    simp only [sample,projection,signedField,mul_sum,mul_assoc]
  rw [ht]
  simp only [adjust,V,mem_filter,hq,true_and]
  split
  · rename_i hs;rw [one_mul,abs_of_nonneg hs]
  rename_i hs
  rw [neg_one_mul,abs_of_neg (lt_of_not_ge hs)]

theorem union_signs {μ : Measure (Space Y)} [IsProbabilityMeasure μ]
    (U : Finset κ) (H : κ → Y → ℝ) (a : Mixed.V3)
    (h : ∀ V ∈ U.powerset, μ.real {r | d ≤ sample (assemble U (signedField V H)) a r} ≤ b) :
    μ.real {r | d ≤ ∑ q ∈ U, |sample (H q) a r|} ≤ (2:ℝ)^U.card*b := by
  let A (V : Finset κ) := {r | d ≤ sample (assemble U (signedField V H)) a r}
  have hu : {r | d ≤ ∑ q ∈ U, |sample (H q) a r|} ⊆ ⋃ V ∈ U.powerset, A V := by
    intro r hr
    obtain ⟨V,hV,hv⟩ := maximize U H a r
    exact Set.mem_iUnion₂.mpr ⟨V,hV,le_trans hr hv.ge⟩
  refine (measureReal_mono hu (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le U.powerset A).trans ?_)
  apply (sum_le_card_nsmul _ _ _ h).trans_eq
  rw [nsmul_eq_mul,card_powerset]
  push_cast
  rfl

theorem pay_signs {n : ℕ} (h : 480000000 ≤ d*τ^2) :
    (2:ℝ)^n*Real.exp (-(n*d*τ^2/240000000)) ≤ Real.exp (-(n*d*τ^2/480000000)) := by
  have hh : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh n)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]

theorem Centered.absolute (hc : Centered U z j H) (h : Blocks F T x U z j)
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ha : Direction a) (hT : 4 ≤ T) (hb : T ≤ B) (hL : 12*B ≤ L+3)
    (ht : 0 < t) (hu : 0 < u) (hr : t/u ≤ margin B)
    (hg : Ground (squareBox he) ω t u ψ)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hj : 480000000 ≤ (j:ℝ)*τ^2)
    (hbig : cutoff * F.card * (Real.log T)^2 ≤ U.card*τ^2) :
    (outcomes (squareBox he) ω ψ p).real
      {r | U.card*τ ≤ ∑ q ∈ U, |sample (H q) a r|} ≤
        Real.exp (-(U.card*(j:ℝ)*τ^2/480000000)) := by
  let := prob_outcomes (squareBox he) ω ψ hp hg.1
  refine (union_signs U H a ?_).trans (pay_signs hj)
  intro V _
  exact ((hc.sign V).balance h (by omega)).tail hp hm ha hT hb hL ht hu hr hg hτ hτ' hbig

end Signal
end Hubbard

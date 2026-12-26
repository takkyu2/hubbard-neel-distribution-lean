module

public import Hubbard.MarkPairs
public import Hubbard.SymbolSlope

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Seed
variable {L N : ℕ} {he : Even (L+3)} {he' : Even (N+3)} {hN : N+3 ≤ L+3}
    {p : ProbabilityMeasure Axis} {F : Finset Cell}
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {ι : Type} {G : Finset ι} {z : ι → Site L} {a b v t u δ : ℝ} {φ : Ket (Site L)}

theorem squareRead_site (hF : F.Nonempty) (x : Y) (hN : N+3 ≤ L+3) :
    SiteBound (squareRead F x hN) (fun _ => 9) := by
  let f := fun i y => insertBox x hN (shiftMap N y i)
  have hf (i) : Function.Injective (f i) :=
    fun _ _ h => add_right_cancel ((insertBox x hN).injective h)
  have hh := SiteBound.sum (I:=F) (fun i _ => SiteBound.sum (I:=F) fun j _ =>
    site_pairs (hf i) (hf j) (by norm_num) innerMark_bound)
  have he (r : Space Y) : squareRead F x hN r = ((F.card:ℝ)^2)⁻¹ *
      ∑ i ∈ F, ∑ j ∈ F, ∑ y, innerMark (r (f i y)) (r (f j y)) := by
    simp only [squareRead,localRead,pairRecord,f,Function.comp_apply,← mul_sum]
    rw [sum_comm (s:=univ)]
    simp_rw [sum_comm (s:=univ) (t:=F)]
  intro i r r' hr
  rw [he,he,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((F.card:ℝ)^2)⁻¹)]
  have hv : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr hF
  exact (mul_le_mul_of_nonneg_left (hh i r r' hr) (by positivity :
    0 ≤ ((F.card:ℝ)^2)⁻¹)).trans_eq (by field_simp)

theorem squareRead_dep (F : Finset Cell) (x : Y) (hN : N+3 ≤ L+3) :
    DependsOn (squareRead F x hN) (Tile.points x (N+3)) := by
  intro r r' hr
  simp only [squareRead,localRead,pairRecord,Function.comp_apply,
    fun y => hr _ (insert_mem x hN y)]

def region (G : Finset ι) (z : ι → Y) (N : ℕ) := G.biUnion fun j => garden (z j) N

theorem region_card (G : Finset ι) (z : ι → Y) (hN : N+3 ≤ L+3) :
    ((region G z N).card:ℝ) ≤ G.card*XY.volume N*9 := by
  have h := card_biUnion_le (s:=G) (t:=fun j => garden (z j) N)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sum,mul_assoc,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro j _
  apply (space_size (A:=Tile.points (z j) (N+3))).trans_eq
  rw [Tile.nodes_card _ hN,XY.volume_eq]
  push_cast
  ring

theorem countRead_slope (he : Even (L+3)) (hF : F.Nonempty) (hN : N+3 ≤ L+3)
    (hz : (G : Set ι).PairwiseDisjoint (fun j => garden (z j) N)) :
    Slope (squareBox he) (region G z N) (countRead F G z hN) 18 := by
  have hs (j : ι) (_hj : j ∈ G) :
      Slope (squareBox he) (garden (z j) N) (squareRead F (z j) hN) (2*9) :=
    SiteBound.slope he (squareRead_site hF (z j) hN) (squareRead_dep F (z j) hN)
  have h := Slope.disjoint_sum (D:=fun j => squareRead F (z j) hN)
    (G:=squareBox he) (b:=2*9) hz hs
  rw [show (2:ℝ)*9 = 18 by norm_num] at h
  unfold region countRead
  convert h using 2

def fee (δ : ℝ) := 16384*18^2*9 + 18*18*(9/4)*δ

theorem choose_tilt (hd : 0 < δ) (hv : v < t) :
    ∃ a : ℝ, 0 < a ∧ 2*(a*18) ≤ 1 ∧ fee δ*a ≤ δ*(t-v) := by
  have hh : 0 < fee δ := by unfold fee; positivity
  have hp := sub_pos.mpr hv
  refine ⟨min (1/36) (δ*(t-v)/fee δ),by positivity,?_,?_⟩
  · linarith only [min_le_left (1/36:ℝ) (δ*(t-v)/fee δ)]
  rw [mul_comm,← le_div_iff₀ hh]
  exact min_le_right _ _

theorem score_estimate {T V : ℝ} (hd : 0 < δ) (ha : 0 < a)
    (hc : 2*(a*18) ≤ 1) (hs : T ≤ V*9) (hv : 0 ≤ V) :
    16384*(a*18)^2*T + 18*(a*18)*(|δ| * (V*(9/4))) ≤ fee δ*a*V := by
  have h : a^2 ≤ a := by nlinarith only [ha,hc]
  rw [abs_of_pos hd]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg a),
    mul_le_mul_of_nonneg_right h hv]

theorem tilt_lower {w : ℝ} (he : Even (L+3)) (he' : Even (N+3))
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ht : 0 < t) (hu : 0 < u) (hg : Ground (squareBox he) ω t u φ)
    (hF : F.Nonempty) (hN : N+3 ≤ L+3)
    (hz : (G : Set ι).PairwiseDisjoint (fun j => garden (z j) N))
    (hd : 0 < δ) (ha : 0 < a) (hc : 2*(a*18) ≤ 1) (hh : fee δ*a ≤ δ*(v-w))
    (hf : ∀ ψ : Ket Y, mass ψ = 1 → Half ω ψ →
      t^2/u * δ * (v * (G.card * XY.volume N) - (ev ψ (tally F G z hN)).re) ≤
        energy (squareBox he) ω t u ψ - energy (squareBox he) ω t u φ) :
    w * (G.card * XY.volume N) ≤
      ∫ r, countRead F G z hN r ∂Bias.law (outcomes (squareBox he) ω φ p)
        (fun r => -a * countRead F G z hN r) := by
  have hs := (countRead_slope he hF hN hz).smul (-a)
  rw [abs_neg,abs_of_pos ha] at hs
  have hr := countRead_rep he he' hp hm hF G z hN
  have h := hr.tilt hf hp hm ht hu hg hs (by positivity) hc (continuous_const.mul hr.1)
  have hV : 0 ≤ G.card * XY.volume N :=
    mul_nonneg (by positivity) (XY.volume_pos N).le
  replace h := h.trans ((score_estimate hd ha hc (region_card G z hN) hV).trans
    (mul_le_mul_of_nonneg_right hh hV))
  apply le_of_mul_le_mul_left _ hd
  linarith only [h]

end Seed
end Hubbard

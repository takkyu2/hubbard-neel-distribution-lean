module

public import Hubbard.AbsoluteFields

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

def coeff (z : Y) (j : ℕ) (w : Y) := if w ∈ Tile.points z j then 1/(j:ℝ)^2 else 0

def block (z : Y) (j : ℕ) (f : Y → ℝ) := (1/(j:ℝ)^2)*∑ w ∈ Tile.points z j, f w

def obs (a : Mixed.V3) (r : Space Y) (w : Y) := component a (r w)

def diff (z y : Y) (j : ℕ) (w : Y) := coeff y j w - coeff z (2*j) w

theorem block_sample (z : Y) (j : ℕ) (a : Mixed.V3) (r : Space Y) :
    sample (coeff z j) a r = block z j (obs a r) := by
  simp [sample,projection,coeff,ite_mul,block,obs,mul_sum]

theorem diff_sample (z y : Y) (j : ℕ) (a : Mixed.V3) (r : Space Y) :
    sample (diff z y j) a r = block y j (obs a r) - block z (2*j) (obs a r) := by
  rw [← block_sample,← block_sample]
  simp only [diff,sample,projection,sub_mul,sum_sub_distrib]

theorem coeff_total (z : Y) (hj : 1 ≤ j) (hL : j ≤ L+3) :
    ∑ w, coeff z j w = 1 := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  simp only [coeff,← sum_filter]
  rw [show univ.filter (fun w => w ∈ Tile.points z j) = Tile.points z j by ext;simp,
    sum_const,Tile.nodes_card _ hL,nsmul_eq_mul]
  push_cast
  field_simp

theorem diff_bound (z y w : Y) (hj : 1 ≤ j) : |diff z y j w| ≤ 1/(j:ℝ)^2 := by
  have hh : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  have hv : 1/((2*j:ℕ):ℝ)^2 ≤ 1/(j:ℝ)^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; nlinarith
  have hp : 0 ≤ 1/((2*j:ℕ):ℝ)^2 := by positivity
  unfold diff coeff
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem diff_centered (hj : 1 ≤ j) (hL : 2*j ≤ L+3) {y : κ → Y}
    (hs : ∀ q ∈ U, Tile.points (y q) j ⊆ Tile.points (z q) (2*j)) :
    Centered U z j (fun q => diff (z q) (y q) j) := by
  have ho (q : κ) (hq : q ∈ U) (w : Y) (hw : w ∉ Tile.points (z q) (2*j)) :
      diff (z q) (y q) j w = 0 := by
    simp [diff,coeff,hw,mt (@hs q hq w) hw]
  refine ⟨fun _ _ _ => diff_bound _ _ _ hj,ho,?_⟩
  intro q hq
  rw [sum_subset (subset_univ _) (fun w _ hw => ho q hq w hw)]
  simp only [diff,sum_sub_distrib,coeff_total (y q) hj (by omega),
    coeff_total (z q) (by omega) hL,sub_self]

def increment (z y : Y) (j : ℕ) (f : Y → ℝ) := |block y j f - block z (2*j) f|

theorem Blocks.increments (h : Blocks F T x U z j) {y : κ → Y}
    (hs : ∀ q ∈ U, Tile.points (y q) j ⊆ Tile.points (z q) (2*j))
    (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (ha : Direction a) (hT : 4 ≤ T) (hb : T ≤ B) (hL : 12*B ≤ L+3)
    (ht : 0 < t) (hu : 0 < u) (hr : t/u ≤ margin B)
    (hg : Ground (squareBox he) ω t u ψ)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hj : 480000000 ≤ (j:ℝ)*τ^2)
    (hbig : cutoff * F.card * (Real.log T)^2 ≤ U.card*τ^2) :
    (outcomes (squareBox he) ω ψ p).real
      {r | U.card*τ ≤ ∑ q ∈ U, increment (z q) (y q) j (obs a r)} ≤
        Real.exp (-(U.card*(j:ℝ)*τ^2/480000000)) := by
  have hc := diff_centered h.side (h.small.trans (by omega)) hs
  simpa only [diff_sample,increment] using
    hc.absolute h hp hm ha hT hb hL ht hu hr hg hτ hτ' hj hbig

end Signal
end Hubbard

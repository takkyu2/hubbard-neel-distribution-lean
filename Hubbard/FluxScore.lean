module

public import Hubbard.FluxProbe

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate
namespace Hubbard.Flux
variable {X : Type} [DecidableEq X] {S R P E U V : Finset X} {f g a b w : X → ℝ}
  {A B C M δ ε : ℝ} {τ : X → X} {locked : Prop}
open Electron Electron.Readout Record Rotations LocalTurn.Tile Signal
variable {n L l j k d : ℕ} {z o : Site L} {s t : Signal.Index} {W : Finset (Site L)}
open Weave
variable {p : Plane} {r r' : Space (Site L)} {i : Site L}

theorem cover (i : Site L) (W : Finset (Site L)) (l : ℕ) :
    (W.filter (fun z => i ∈ points z l)).card ≤ l^2 := by
  have h : Copies (fun z : Site L => z) 1 := by
    intro y
    apply card_le_one.mpr
    intro v hv z hz
    exact (mem_filter.mp hv).2.trans (mem_filter.mp hz).2.symm
  rw [← mul_one (l^2)]
  apply le_trans _ (h.support i l)
  exact card_le_card (filter_subset_filter _ (subset_univ _))

def chart (p : Plane) (C : ℝ) (r : Space (Site L)) (j : ℕ) (z : Site L) :=
  (model j).angle p z C r

theorem chart_bound (p : Plane) (hc : 0 ≤ C) (r : Space (Site L)) (j : ℕ) (z : Site L) :
    |chart p C r j z| ≤ C := cut_abs hc _

theorem chart_sum (p : Plane) (hc : 0 ≤ C) (W : Finset (Site L)) (hj : Between n j)
    (h : Large n) (hr : ∀ z, z ≠ i → r z = r' z) :
    (∑ z ∈ W, |chart p C r j z - chart p C r' j z|) ≤ (side n:ℝ)^2 * (2*C) := by
  have hw : (model j).width ≤ side n := by
    apply (hj.width h).trans
    rw [side,show n^170 = n*n^169 from pow_succ' n 169]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) h.hundred)
  have hz (z : Site L) (_hz : z ∈ W) : |chart p C r j z - chart p C r' j z| ≤
      if i ∈ points z (side n) then 2*C else 0 := by
    split
    · rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (chart_bound p hc _ _ _) (chart_bound p hc _ _ _))
    rename_i hi
    have he : chart p C r j z = chart p C r' j z :=
      (model j).angle_dep p z C fun q hq =>
        hr q (fun h => hi (h ▸ points_mono z hw hq))
    rw [he,sub_self,abs_zero]
  apply (sum_le_sum hz).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cover i W (side n)) (by positivity)

def Probe.score (P : Probe W n l) (p : Plane) (C : ℝ) (r : Space (Site L)) :=
  P.value (chart p C r) / l

theorem Probe.score_cont (P : Probe W n l) (p : Plane) (C : ℝ) :
    Continuous (P.score p C) := by
  unfold score value pairing
  apply Continuous.div_const
  exact continuous_finsetSum _ fun z _ => continuous_const.mul
    (((model P.right).angle_cont _ _ C).sub ((model P.left).angle_cont _ _ C))

theorem Probe.score_bound (P : Probe W n l) (p : Plane) (hc : 0 ≤ C)
    (r : Space (Site L)) : |P.score p C r| ≤ W.card*(2*C)/(l:ℝ)^2 := by
  have h := P.flow.weak (chart p C r P.left) (chart p C r P.right)
    (fun h => by rw [P.eq h])
  rw [score,value,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
  refine (div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (sum_le_card_nsmul _ _ (2*C) ?_) (by positivity))) (Nat.cast_nonneg _)).trans_eq ?_
  · intro z _
    rw [two_mul]
    exact add_le_add (chart_bound p hc r _ z) (chart_bound p hc r _ z)
  rw [nsmul_eq_mul]
  ring

theorem Probe.score_site (P : Probe W n l) (p : Plane) (hc : 0 ≤ C) (h : Large n) :
    SiteBound (P.score p C) (fun _ => (side n:ℝ)^2 * (4*C)/(l:ℝ)^2) := by
  intro i r r' hr
  rw [score,score,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l),
    value,value,pairing_balance]
  have h₀ := P.flow.weak (chart p C r P.left-chart p C r' P.left)
    (chart p C r P.right-chart p C r' P.right) (fun h => by rw [P.eq h])
  simp only [Pi.sub_apply,sum_add_distrib] at h₀
  exact (div_le_div_of_nonneg_right (h₀.trans <| mul_le_mul_of_nonneg_left (add_le_add
    (chart_sum p hc W P.lo h hr) (chart_sum p hc W P.hi h hr)) (by positivity))
    (Nat.cast_nonneg _)).trans_eq (by ring)

end Hubbard.Flux

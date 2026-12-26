module

public import Hubbard.SmoothWindow

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Signal
variable {L : ℕ} {he : Even (L+3)} {p : ProbabilityMeasure Axis}
    {a : Mixed.V3} {g : Site L → ℝ}
    {m d b t u c : ℝ} {φ ψ : Ket (Site L)}
local notation "Y" => Site L
local notation "ω" => spinOrder (Site L)
open LocalTurn.Patch
variable {ι κ : Type} {T B j : ℕ} {F : Finset ι} {x : ι → Site L}
  {U : Finset κ} {z : κ → Site L} {τ : ℝ} {H : κ → Site L → ℝ}
variable {n e S : ℕ} {l : κ → Site L}
open Tile
variable {μ : Measure (Space (Site L))} [IsProbabilityMeasure μ]
  {i k : ℕ}
variable {N : ℕ} {hN : N+3 ≤ L+3} {r : Space (Site L)}
open Seed
variable {v w η : ℝ}
variable {M ε : ℝ} {f K : Site L → ℝ} {o : Site L}

theorem coeff_positive (x : Y) (j : ℕ) (w : Y) : 0 ≤ coeff x j w := by
  unfold coeff
  split <;> positivity

theorem coeff_avg (x : Y) (j : ℕ) (f : Y → ℝ) :
    avg (coeff x j) f = block x j f := by
  simp [avg,coeff,block,ite_mul,mul_sum]

theorem shift_sum (K : Y → ℝ) (p : Index) : (∑ x, K (walk x p)) = ∑ x, K x :=
  Equiv.sum_comp (Equiv.addRight ((p.1:Coord L),(p.2:Coord L))) K

theorem shift_subsquare {p : Index} (hp : p ∈ grid e) (x : Y) (hs : e ≤ j)
    {w : Y} (hw : w ∈ points x (j-e)) :
    walk w p ∈ points x j := by
  obtain ⟨v,hv,rfl⟩ := in_square.mp hw
  apply in_square.mpr
  refine ⟨v+p,?_,(walk_walk x v p).symm⟩
  rw [in_grid] at hv hp ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega

theorem shift_estimate {p : Index} (hp : p ∈ grid e) (x : Y) (hs : e ≤ j)
    (w : Y) : |coeff x j (walk w p) - coeff x j w| ≤
      coeff x j (walk w p) + coeff x j w -
        (if w ∈ points x (j-e) then 2/(j:ℝ)^2 else 0) := by
  split
  · rename_i hw
    have hi := points_mono x (Nat.sub_le j e) hw
    have ht := shift_subsquare hp x hs hw
    simp only [coeff,ite_eq_left hi,ite_eq_left ht,sub_self,abs_zero]
    apply le_of_eq
    ring
  rw [sub_zero]
  simpa only [abs_of_nonneg (coeff_positive x j (walk w p)),abs_of_nonneg (coeff_positive x j w)]
    using abs_sub (coeff x j (walk w p)) (coeff x j w)

theorem shift_box {p : Index} (hp : p ∈ grid e) (x : Y)
    (hj : 0 < j) (hs : e ≤ j) (hL : j ≤ L+3) :
    ∑ w, |coeff x j (walk w p) - coeff x j w| ≤ 4*(e:ℝ)/j := by
  have hh := sum_le_sum (s:=univ) fun w _ => shift_estimate hp x hs w
  apply hh.trans
  rw [sum_sub_distrib,sum_add_distrib,shift_sum,coeff_total _ hj hL,← sum_filter]
  rw [show univ.filter (fun w => w ∈ points x (j-e)) = points x (j-e) by ext;simp,
    sum_const,nsmul_eq_mul,nodes_card _ (by omega : j-e ≤ L+3)]
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  push_cast [Nat.cast_sub hs]
  field_simp
  linarith only [sq_nonneg (e:ℝ)]

theorem box_smooth (x : Y) (hj : 0 < j) (hs : e ≤ j) (hL : j ≤ L+3)
    (hi : points x j ⊆ points o S) (hM : 1/(j:ℝ)^2 ≤ M/(S:ℝ)^2)
    (hε : 4*(e:ℝ)/j ≤ ε) : Smooth S e o M ε (coeff x j) := by
  refine ⟨coeff_positive _ _,coeff_total x hj hL,?_,?_,?_⟩
  · intro w
    rw [abs_of_nonneg (coeff_positive x j w)]
    unfold coeff
    split
    · exact hM
    exact le_trans (by positivity) hM
  · exact fun w hw => ite_eq_right (mt (@hi w) hw)
  exact fun _ hp => (shift_box hp x hj hs hL).trans hε

theorem Steady.box (h : Steady S e v η o r) (M₀ : 0 ≤ M)
    (hL : S ≤ L+3) (x : Y) (he : 0 < e) (hs : e ≤ j) (hu : j ≤ S)
    (hi : points x j ⊆ points o S) (hM : 1/(j:ℝ)^2 ≤ M/(S:ℝ)^2)
    (hε : 4*(e:ℝ)/j ≤ ε) (i : Fin 3) :
    |block x j (spin r i) - block o (2*S) (spin r i)| ≤ ε*(3/2) + M*η := by
  rw [← coeff_avg]
  exact h.approx (box_smooth x (he.trans_le hs) hs (hu.trans hL) hi hM hε)
    M₀ hL (by omega) (by omega) he i

theorem box_ratio {C : ℝ} (x : Y) (hj : 0 < j) (hs : e ≤ j) (hu : j ≤ S)
    (hl : S ≤ L+3) (hi : points x j ⊆ points o S) (hc : (S:ℝ) ≤ C*j) :
    Smooth S e o (C^2) (4*C*e/S) (coeff x j) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hv : 0 < (S:ℝ) := by exact_mod_cast hj.trans_le hu
  apply box_smooth x hj hs (hu.trans hl) hi
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
    exact pow_le_pow_left₀ hv.le hc _
  rw [div_le_div_iff₀ hj' hv]
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) e)]

end Signal
end Hubbard

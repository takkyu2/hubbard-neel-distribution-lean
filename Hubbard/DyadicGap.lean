module

public import Hubbard.GridIncrement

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

def tolerance (i : ℕ) := (99/100:ℝ)^i

theorem tolerance_pos (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity

theorem tolerance_anti : Antitone tolerance := by
  intro i j h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem tolerance_le (i : ℕ) : tolerance i ≤ 1 :=
  (tolerance_anti (Nat.zero_le i)).trans_eq (by simp [tolerance])

theorem tolerance_rec (i : ℕ) : 100*tolerance (i+1) + tolerance i = 100*tolerance i := by
  rw [tolerance,tolerance,pow_succ]
  ring

theorem tolerance_adv (i : ℕ) :
    (↑(2^i:ℕ):ℝ)*tolerance i^2 ≤ (2^(i+1):ℕ)*tolerance (i+1)^2 := by
  push_cast
  rw [tolerance,tolerance,pow_succ (2:ℝ) i,pow_succ (99/100:ℝ) i]
  linarith only [show 0 ≤ (2:ℝ)^i*((99/100:ℝ)^i)^2 by positivity]

theorem tolerance_rate :
    Tendsto (fun i => (↑(2^i:ℕ):ℝ)*tolerance i^2) atTop atTop := by
  have h : (1:ℝ) < 2*(99/100:ℝ)^2 := by norm_num
  simpa only [tolerance,Nat.cast_pow,Nat.cast_ofNat,mul_pow,← pow_mul,mul_comm (2:ℕ)]
    using tendsto_pow_atTop_atTop_of_one_lt h

theorem probBound_anti (U : Finset κ) (S : ℕ) (h : i ≤ k) :
    probBound U S (tolerance i) ≤ probBound U S (tolerance k) := by
  unfold probBound
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tolerance_pos _).le (tolerance_anti h) 2) (by positivity)) (by norm_num)

theorem chain_prob {f g : Space Y → ℝ} {A B C D : ℝ}
    (hg : μ.real {r | A < g r} ≤ C) (hf : μ.real {r | g r+B < f r} ≤ D) :
    μ.real {r | A+B < f r} ≤ C+D := by
  have hh : {r | A+B < f r} ⊆ {r | A < g r} ∪ {r | g r+B < f r} := by
    intro r hr
    change A < g r ∨ g r+B < f r
    exact or_iff_not_imp_left.mpr fun h => lt_of_le_of_lt
      (add_le_add_left (le_of_not_gt h) _) hr
  exact (measureReal_mono hh (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hg hf))

theorem Increments.chain (h : Increments T μ a) (hL : T ≤ L+3)
    (hU : Blocks F T x U z (2^(i+k)))
    (hs : 480000000 ≤ (↑(2^i:ℕ):ℝ)*tolerance i^2)
    (hb : cutoff * F.card * (Real.log T)^2 ≤ U.card*tolerance (i+k)^2) :
    μ.real {r | weight U (2^(i+k)) * (100*tolerance i) <
      totalGap (2^(i+k)) (2^i) U z (obs a r)} ≤
      ((k:ℝ)+1)*probBound U (2^(i+k)) (tolerance (i+k)) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul]
    apply le_trans _ (h.last hU (tolerance_pos _) (tolerance_le _) hs hb)
    apply measureReal_mono _ (measure_ne_top μ _)
    exact fun r hr => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show tolerance i ≤ 100*tolerance i by linarith only [tolerance_pos i])
      (by unfold weight;positivity : 0 ≤ weight U (2^(i+0)))) hr
  | succ k ih =>
    have hx : 2^(i+k.succ) = 2^k*(2*2^i) := by rw [show i+k.succ = k+(i+1) by omega,
      pow_add,pow_succ,mul_comm (2^i:ℕ)]
    have hy := ih (i:=i+1) (by rwa [show i+1+k = i+k.succ by omega])
      (hs.trans (tolerance_adv _)) (by rwa [show i+1+k = i+k.succ by omega])
    rw [show i+1+k = i+k.succ by omega,pow_succ',hx] at hy
    have hbi : cutoff * F.card * (Real.log T)^2 ≤ U.card*tolerance i^2 :=
      hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tolerance_pos _).le
        (tolerance_anti (by omega)) 2) (by positivity))
    rw [hx] at hU ⊢
    have hh := h.step hL hU (by positivity) (tolerance_pos i) (tolerance_le i) hs hbi
    have hr := chain_prob hy (hh.trans (probBound_anti _ _ (by omega : i ≤ i+k.succ)))
    rw [← mul_add,tolerance_rec,← add_one_mul] at hr
    rw [Nat.cast_succ]
    exact hr

def risk (U : Finset κ) (n : ℕ) := ((n:ℝ)+1)*probBound U (2^n) (tolerance n)

theorem Increments.dyadic (h : Increments T μ a) (hL : T ≤ L+3)
    (hU : Blocks F T x U z (2^n)) (hi : i ≤ n)
    (hs : 480000000 ≤ (↑(2^i:ℕ):ℝ)*tolerance i^2)
    (hb : cutoff * F.card * (Real.log T)^2 ≤ U.card*tolerance n^2) :
    μ.real {r | weight U (2^n) * (100*tolerance i) <
      totalGap (2^n) (2^i) U z (obs a r)} ≤ risk U n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  refine (h.chain hL hU hs hb).trans ?_
  apply mul_le_mul_of_nonneg_right (by gcongr;omega) (by unfold probBound; positivity)

end Signal
end Hubbard

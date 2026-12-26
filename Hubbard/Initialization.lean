module

public import Hubbard.SeedRate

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

theorem side_large : Tendsto (fun n : ℕ => 2^n-3 : ℕ → ℕ) atTop atTop := by
  have h : Tendsto (fun n : ℕ => 2^n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  exact tendsto_atTop.2 fun b => (h.eventually (eventually_ge_atTop (b+3))).mono fun n hn =>
    by omega

theorem side_add {n : ℕ} (hn : 2 ≤ n) : 2^n = 2^n-3+3 := by
  have hx : 2^2 ≤ (2^n:ℕ) := Nat.pow_le_pow_right (by decide) hn
  omega

theorem side_even {n : ℕ} (hn : 2 ≤ n) : Even (2^n-3+3) := by
  rw [← side_add hn]
  exact Even.pow_of_ne_zero (by decide : Even 2) (by omega)

def Initial (p : ProbabilityMeasure Axis) (v w : ℝ) (n k : ℕ) (r₀ : ℝ) : Prop :=
  ∀ {L : ℕ} (he : Even (L+3)) {T B : ℕ}, 4 ≤ T → T ≤ B → 12*B ≤ L+3 →
    ∀ {ι κ : Type} {F : Finset ι} {x : ι → Site L} {U : Finset κ} {z : κ → Site L},
      Blocks F T x U z (2^n) →
      cutoff * F.card * (Real.log T)^2 ≤ U.card*tolerance n^2 →
      ∀ {t u : ℝ}, 0 < t → 0 < u → t/u ≤ min r₀ (margin B) →
        ∀ {ψ : Ket (Site L)}, Ground (squareBox he) (spinOrder _) t u ψ →
          (outcomes (squareBox he) (spinOrder _) ψ p).real
            (failures U z n k v (width v w k)) ≤ Real.exp (-(U.card*rate n))

/-- Electronic initialization at a fixed dyadic scale, uniform over the record
origins, their number and the overall torus. The ratio cutoff can depend on the scale. -/
theorem initial (hp : Mixed.Uniform p) (hm : MeasurePreserving opposite (ref p) (ref p))
    (hv : 0 ≤ v) (hw : v < w) (hw' : w < R^2) :
    ∀ᶠ n : ℕ in atTop, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ k : ℕ, k ≤ n →
      480000000 ≤ (↑(2^k:ℕ):ℝ)*tolerance k^2 → Initial p v w n k r₀ := by
  obtain ⟨i,hi,hn⟩ := start_scales hw
  obtain ⟨c,hc,hf⟩ := fixed_tail hp hm (box_nonempty (show 0 < 2^i by positivity)) hw'
  filter_upwards [side_large.eventually hf,eventually_ge_atTop 2,eventually_ge_atTop i,
    hn,total_rate hc] with n hf hn hi' hq hrate
  obtain ⟨r₀,h₀,hh⟩ := hf (side_even hn)
  refine ⟨r₀,h₀,?_⟩
  intro k hk hs L he T B hT hb hL ι κ F x U z hz hbig t u ht hu hr ψ hg
  let := prob_outcomes (squareBox he) (spinOrder _) ψ hp hg.1
  by_cases hU : 0 < U.card
  · have hS := side_add hn
    have htL : T ≤ L+3 := by omega
    have hN : 2^n-3+3 ≤ L+3 := by have := hz.small; omega
    have hZ : Blocks F T x U z (2^n-3+3) := hS ▸ hz
    have hy := hh he hN ht hu (le_min_iff.mp hr).1 hZ.gardens hg
    have ha (l : Fin 3) : Increments T (outcomes (squareBox he) (spinOrder _) ψ p) (coord l) :=
      controls hp hm (coord_dir l) hT hb hL ht hu (le_min_iff.mp hr).2 hg
    apply (failed_prob ha htL hz hi' hk hi hs hbig hv (width_pos hw _) hS hN (hq k) hy).trans
    have heq : U.card * XY.volume (2^n-3) = weight U (2^n) := by
      rw [weight,XY.volume_eq]
      have hh := congrArg (fun a : ℕ => (a:ℝ)) hS
      simp only [Nat.cast_add,Nat.cast_ofNat] at hh
      rw [hh]
    rw [heq]
    exact hrate U hU
  rw [Nat.eq_zero_of_not_pos hU,Nat.cast_zero,zero_mul,neg_zero,Real.exp_zero]
  exact measureReal_le_one

end Signal
end Hubbard

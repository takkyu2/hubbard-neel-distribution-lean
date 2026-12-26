module

public import Hubbard.Mixture

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {A B C E : Channel M} {H K : Operator M}

def board (H : Operator M) (t : ℝ) := overlap (Flow.U H t)

def logZ (H : Operator M) (t : ℝ) := Real.log (board H t)

structure Slice (o : Order M) (F : ℝ → Channel M) (H : Operator M) : Prop where
  initial : F 0 = 1
  tangent : HasDerivAt (fun x => lifted (F x)) H 0
  valid : ∀ᶠ x in 𝓝[>] (0:ℝ), Good o (F x) ∧ Mixture (lifted (F x))

def Approx (o : Order M) (H : Operator M) := ∃ F, Slice o F H

variable {o} {F G : ℝ → Channel M} {t : ℝ}

theorem Slice.mul (h : Slice o F H) (k : Slice o G K) :
    Slice o (fun x => F x * G x) (H+K) := by
  refine ⟨by simp [h.initial,k.initial],?_,?_⟩
  · simpa only [lifted_mul,h.initial,k.initial,lifted_one,one_mul,mul_one,Pi.mul_apply]
      using! h.tangent.mul k.tangent
  filter_upwards [h.valid,k.valid] with x hx kx
  rw [lifted_mul]
  exact ⟨hx.1.mul kx.1,hx.2.mul kx.2⟩

def stages (F : ℝ → Channel M) (t : ℝ) (n : ℕ) := (F (t*(n:ℝ)⁻¹))^n

theorem time_small (ht : 0 < t) :
    Tendsto (fun n : ℕ => t * (n:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul t
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 0 < t * (n:ℝ)⁻¹
  positivity

theorem Slice.stages_ok (h : Slice o F H) (ht : 0 < t) :
    ∀ᶠ n in atTop, Good o (stages F t n) ∧ Mixture (lifted (stages F t n)) := by
  filter_upwards [(time_small ht).eventually h.valid] with n hn
  rw [stages,lifted_pow]
  exact ⟨hn.1.pow _,hn.2.pow _⟩

theorem Slice.product (h : Slice o F H) (t : ℝ) :
    Tendsto (fun n => lifted (stages F t n)) atTop (𝓝 (Flow.U H t)) := by
  have hd : HasDerivAt (fun x : ℝ => lifted (F (t*x))) (t • H) 0 := by
    have hs := (hasDerivAt_id' (0:ℝ)).const_mul t
    rw [mul_one] at hs
    exact (show HasDerivAt (fun x => lifted (F x)) H (t*0) by simpa using h.tangent).scomp 0 hs
  simpa only [stages,lifted_pow,Flow.U] using ProductLimit.product hd (by simp [h.initial])

theorem Slice.sample (h : Slice o F H) (t : ℝ) :
    Tendsto (fun n => (val (stages F t n) 1).re) atTop (𝓝 (Transverse.board H t)) := by
  simpa only [val_lifted,Function.comp_def,Transverse.board,overlap] using
    (overlap_continuous.tendsto _).comp (h.product t)

theorem Slice.lower (h : Slice o F H) (ht : 0 < t) : 1 ≤ board H t := by
  apply ge_of_tendsto (h.sample t)
  filter_upwards [h.stages_ok ht] with _ hn using hn.1.lower

theorem Slice.limit (h : Slice o F H) (ht : 0 < t) :
    Tendsto (fun n => cost (stages F t n)) atTop (𝓝 (logZ H t)) :=
  (h.sample t).log (zero_lt_one.trans_le (h.lower ht)).ne'

theorem Approx.lower (h : Approx o H) (ht : 0 < t) : 1 ≤ board H t :=
  h.choose_spec.lower ht

theorem Approx.bounds (h : Approx o H) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ t : ℝ, 0 < t → ‖Flow.U H t‖ ≤ c * board H t := by
  obtain ⟨c,hc,hb⟩ := mixture_bound M
  obtain ⟨F,h⟩ := h
  refine ⟨c,hc,fun t ht => ?_⟩
  apply le_of_tendsto_of_tendsto (h.product t).norm ((h.sample t).const_mul c)
  filter_upwards [h.stages_ok ht] with n hn
  rw [val_lifted]
  exact hb _ hn.2

end Transverse
end Hubbard

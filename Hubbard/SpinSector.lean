module

public import Hubbard.Response
public import Hubbard.Reference

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

open XY.Square Infrared Finset
namespace Reference

variable {L : ℕ}
local notation "X" => Site L
local notation "N" => XY.volume L

def penalty (σ : Config X) : ℝ := if allowed σ then 0 else 1
def expect (ψ : Ket X) (f : Config X → ℝ) := val ψ (fun τ => f (τ ∘ up _))
def feasible (L : ℕ) := {ψ : Ket (Site L) | mass ψ = 1 ∧ expect ψ penalty = 0}

def slack (ψ : Ket X) :=
  ∑ τ ∈ parts (up X), excess (XY.slice (up X) ψ τ)

theorem expect_eq (ψ : Ket X) (hn : mass ψ = 1) (f : Config X → ℝ) :
    expect ψ f = ∑ τ ∈ parts (up X), val (XY.slice (up X) ψ τ) f :=
  (split_val (up X) ψ hn f).symm

theorem continuous_expect (f : Config X → ℝ) :
    Continuous fun ψ => expect ψ f := by
  unfold expect Infrared.val
  fun_prop

theorem compact (L : ℕ) : IsCompact (feasible L) :=
  (unit_compact _).inter_right (isClosed_eq (continuous_expect penalty) continuous_const)

theorem continuous_slack (L : ℕ) : Continuous (slack (L:=L)) := by
  have hc : Continuous (excess (L:=L)) :=
    (Complex.continuous_re.comp (continuous_ev _)).sub
      (continuous_const.mul continuous_mass)
  unfold slack
  apply continuous_finsetSum
  intro τ _
  exact hc.comp (continuous_pi fun σ => continuous_apply _)

variable {ψ : Ket (Site L)}

theorem good_slice (h : ψ ∈ feasible L) (τ : Config (Exterior (up X))) :
    ZeroSpin (XY.slice (up X) ψ τ) := by
  have he := h.2
  rw [expect_eq ψ h.1] at he
  have hp (x : Wave X) (σ : Config X) : 0 ≤ ‖x σ‖^2 * penalty σ :=
    mul_nonneg (sq_nonneg _) (by unfold penalty;split <;> simp)
  have hv := (sum_eq_zero_iff_of_nonneg
    (fun v _ => sum_nonneg fun σ _ => hp (XY.slice (up X) ψ v) σ)).mp he τ
      (by simp [parts])
  intro σ hn
  have hh := (sum_eq_zero_iff_of_nonneg (fun σ _ => hp (XY.slice (up X) ψ τ) σ)).mp hv σ
    (mem_univ _)
  by_contra ha
  rw [penalty,ite_eq_right ha,mul_one] at hh
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)).ne' hh

theorem slack_nn (he : Even (L+3)) (v : Ket X) : 0 ≤ slack v :=
  sum_nonneg fun _ _ => excess_nn he _

theorem exact_slices (he : Even (L+3)) (h : ψ ∈ feasible L) (hz : slack ψ = 0) :
    (∃ φ : Wave X, Ground φ) ∧ ∀ φ : Wave X, Ground φ →
      ∀ f : Config X → ℝ, expect ψ f = val φ f := by
  have hs (τ : Config (Exterior (up X))) :
      excess (XY.slice (up X) ψ τ) = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => excess_nn he _)).mp hz τ (by simp [parts])
  constructor
  · have ht : ∃ τ, XY.slice (up X) ψ τ ≠ 0 := by
      by_contra! hg
      have hh := split_mass (up X) ψ
      simp only [hg,mass_zero_wave,sum_const_zero,h.1] at hh
      exact zero_ne_one hh
    obtain ⟨τ,ht⟩ := ht
    obtain ⟨c,φ,hφ,_⟩ := normalized _ (good_slice h τ) (hs τ) ht
    exact ⟨φ,hφ⟩
  intro φ hφ f
  rw [expect_eq ψ h.1]
  simp only [val_unique he hφ _ (good_slice h _) (hs _) f,← sum_mul,
    split_mass (up X) ψ,h.1,one_mul]

end Reference
end Hubbard

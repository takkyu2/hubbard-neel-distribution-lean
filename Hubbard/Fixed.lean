module

public import Hubbard.SpinSector
public import Hubbard.ElectronicWindow

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Sample
open XY.Square
variable (s : Sample)

open Reference Infrared

theorem encoded_feasible : s.encoded ∈ feasible s.L := by
  refine ⟨s.norm_encoded,?_⟩
  change s.spinLaw.E penalty = 0
  rw [s.spinLaw_eq]
  change (∑ σ, ‖s.v σ‖^2 * penalty (σ ∘ up _)) = 0
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hn : s.v σ = 0
  · simp [hn]
  have hc := s.spin.balanced s.gs.2.1 true
  rw [half_size (volume_even s.even)] at hc
  have hh := (count_iff s.o _ _ _).mp hc σ hn
  change _ * (if allowed _ then (0:ℝ) else 1) = 0
  rw [ite_eq_left (show allowed (σ ∘ up _) from hh),mul_zero]

end Sample

namespace Reference

def power {L : ℕ} (k : ℕ) (σ : Config (Site L)) := (Window.avg (Infrared.Z σ)) ^ k

end Reference

namespace Sample
open XY.Square Reference Infrared
variable (s : Sample)

theorem power_diff (k : ℕ) :
    |expect s.encoded (power k) - s.M k| ≤ k * s.loss := by
  change |s.spinLaw.E (power k) - _| ≤ _
  rw [s.spinLaw_eq,M,zmoment _ _ _ s.gs.1]
  apply Window.reset _ (fun σ => Infrared.Z (σ ∘ up _)) _ defect
  · exact fun σ i => (Z_abs _ _).le.trans (by norm_num)
  · exact fun σ i => (zSign_bound _ σ i).trans (by norm_num)
  intro σ i
  change |Torus.sign i * bitZ σ i - Torus.sign i * zSite σ i| ≤ _
  rw [← mul_sub,abs_mul,Torus.sign_abs,one_mul,defect_distance]
  linarith only [defect_nn σ i]

theorem approximate {L : ℕ} (hl : s.L = L) (hr : s.rate ≤ 1/64) (k : ℕ) :
    ∃ ψ ∈ feasible L, slack ψ ≤ XY.volume L * (560000*s.rate) ∧
      |expect ψ (power k) - s.M k| ≤ k * (16*s.rate) := by
  subst L
  refine ⟨s.encoded,s.encoded_feasible,?_,
    (s.power_diff k).trans (mul_le_mul_of_nonneg_left s.loss_le (by positivity))⟩
  rw [Reference.slack,split_excess _ s.norm_encoded]
  exact mul_le_mul_of_nonneg_left (s.spin_excess hr) (volume_pos _).le

end Sample
end Hubbard

noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

namespace Reference
variable {L : ℕ} {s : ℕ → Sample}
local notation "X" => Site L
local notation "N" => XY.volume L

theorem cluster (he : Even (L+3)) (hl : ∀ n, (s n).L = L)
    (hr : Tendsto (fun n => (s n).rate) atTop (𝓝 0)) (k : ℕ) :
    ∃ ψ ∈ feasible L, slack ψ = 0 ∧ ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧
      Tendsto (fun n => (s (g n)).M k) atTop (𝓝 (expect ψ (power k))) := by
  have ha (n : ℕ) : ∃ ψ : Ket X, (s n).rate ≤ 1/64 →
      ψ ∈ feasible L ∧ slack ψ ≤ N * (560000*(s n).rate) ∧
      |expect ψ (power k) - (s n).M k| ≤ k * (16*(s n).rate) := by
    by_cases hb : (s n).rate ≤ 1/64
    · obtain ⟨ψ,hψ,hc⟩ := (s n).approximate (hl n) hb k
      exact ⟨ψ,fun _ => ⟨hψ,hc⟩⟩
    exact ⟨0,fun h => (hb h).elim⟩
  choose Φ hΦ using ha
  have hb : ∀ᶠ n in atTop, (s n).rate ≤ 1/64 :=
    hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/64))
  obtain ⟨ψ,hψ,g,hg,ht⟩ := (compact L).tendsto_subseq' (x:=Φ)
    (hb.mono (fun n hn => (hΦ n hn).1)).frequently
  have hu := hg.tendsto_atTop
  have hz : slack ψ ≤ 0 := by
    have h₁ := (continuous_slack L).continuousAt.tendsto.comp ht
    have h₂ : Tendsto (fun n => N * (560000*(s (g n)).rate)) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using ((hr.comp hu).const_mul 560000).const_mul N
    exact le_of_tendsto_of_tendsto h₁ h₂
      ((hu.eventually hb).mono (fun n hn => (hΦ (g n) hn).2.1))
  refine ⟨ψ,hψ,le_antisymm hz (slack_nn he _),g,hu,?_⟩
  apply ((continuous_expect (power k)).continuousAt.tendsto.comp ht).congr_dist
  have hd : Tendsto (fun n => (k:ℝ)*(16*(s (g n)).rate)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using ((hr.comp hu).const_mul 16).const_mul (k:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [hu.eventually hb] with n hn
  rw [Real.dist_eq]
  exact (hΦ (g n) hn).2.2

theorem exists_ground (he : Even (L+3)) : ∃ φ : Wave X, Ground φ := by
  choose ψ hψ using fun n : ℕ => Electron.Square.nonempty he 1 (n+1)
  let s (n : ℕ) : Sample := ⟨L,he,1,n+1,one_pos,by positivity,ψ n,hψ n⟩
  have hr : Tendsto (fun n => (s n).rate) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v,hv,hz,_⟩ := cluster he (fun _ => rfl) hr 0
  exact (exact_slices he hv hz).1

theorem fixed (he : Even (L+3)) (hl : ∀ n, (s n).L = L)
    (hr : Tendsto (fun n => (s n).rate) atTop (𝓝 0))
    (φ : Wave X) (hφ : Ground φ) (k : ℕ) :
    Tendsto (fun n => (s n).M k) atTop (𝓝 (Infrared.val φ (power k))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply recover_eventual
  intro f hf
  obtain ⟨ψ,hψ,hz,g,_,ht⟩ := cluster (s:=s ∘ f) he (fun _ => hl _) (hr.comp hf) k
  rw [(exact_slices he hψ hz).2 φ hφ _] at ht
  exact ⟨g,Metric.tendsto_nhds.mp ht _ hε⟩

end Reference
end Hubbard

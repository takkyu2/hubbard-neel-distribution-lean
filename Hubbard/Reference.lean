module

public import Hubbard.Source
public import Hubbard.Irreducible
public import XXZ.Perron

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix

namespace Hubbard
open Electron

open XY.Square Infrared
namespace Reference

variable {L : ℕ}
local notation "X" => Site L
local notation "N" => XY.volume L

def ZeroSpin (φ : Wave X) := ∀ σ, φ σ ≠ 0 → allowed σ

structure Ground (φ : Wave X) : Prop where
  unit : mass φ = 1
  minimal : excess φ = 0
  balance : ZeroSpin φ

variable {φ ψ : Wave (Site L)}

private def remaining {M : Type} [Fintype M] (τ σ : Config M) :=
  (Electron.occupied τ \ Electron.occupied σ).card

theorem exchange_zero (h : ∀ e, e ∈ preserveZero φ)
    {σ τ : Config X} (hz : φ σ = 0) (he : number σ = number τ) : φ τ = 0 := by
  by_cases ht : σ = τ
  · exact ht ▸ hz
  obtain ⟨i,hsi,hi⟩ := extra he ht
  obtain ⟨j,hj,hsj⟩ := extra he.symm (Ne.symm ht)
  have hn : i ≠ j := by rintro rfl; simp_all
  have hh := exchange_zero h hz (he.trans (move_number hi hj).symm)
  have hswap : Electron.move τ i j = τ ∘ Equiv.swap i j := by
    rw [swap_of_bits hn,hj,hi]
    funext k
    by_cases hj' : k=j <;> by_cases hi' : k=i <;> simp [Electron.move,Function.update_apply,hj',hi']
  rw [hswap] at hh
  have hv : φ ((τ ∘ Equiv.swap i j) ∘ Equiv.swap i j) = 0 := h _ _ hh
  rwa [show (τ ∘ Equiv.swap i j) ∘ Equiv.swap i j = τ by funext k; simp] at hv
termination_by remaining τ σ
decreasing_by exact move_closer hi hsi hsj

theorem Ground.gauged (he : Even (L+3)) (h : Ground φ) :
    XY.Square.Ground (1/2) 1 2 L (Torus.switch φ) := by
  refine ⟨(Torus.switch_mass _).trans h.unit,?_⟩
  intro η hn
  have hm := h.minimal
  rw [excess,Torus.box_gauge he,h.unit,(Torus.heis_ground he).choose_spec.2.2] at hm
  obtain ⟨ζ,hζ⟩ := XY.Square.exists_ground (1/2) 1 2 L
  rw [hζ.pressure,neg_div,neg_neg,add_mul,div_mul_cancel₀ _ (volume_pos L).ne'] at hm
  linarith only [hm,hζ.2 η hn]

theorem Ground.phase (he : Even (L+3)) (h : Ground φ) (g : Ground ψ) :
    ∃ c : ℂ, ‖c‖^2 = 1 ∧ ψ = c • φ := by
  obtain ⟨σ,hσ⟩ : ∃ σ, φ σ ≠ 0 := by
    by_contra! hz
    have hm := h.unit
    simp [mass,hz] at hm
  have hu := h.gauged he
  have hv := g.gauged he
  have hψ := (hu.iff_eigen (Torus.switch ψ)).mp (by
    rw [hv.1,mul_one]
    exact le_antisymm (hv.2 _ hu.1) (hu.2 _ hv.1))
  let c := ψ σ / φ σ
  let η := Torus.switch ψ - c • Torus.switch φ
  have hk : XY.Square.AtEnergy (1/2) 1 2
      (XY.Square.energy (1/2) 1 2 L (Torus.switch φ)) L η := by
    simpa only [one_smul] using hψ.combo hu.eigen 1 c
  have hi : ∀ e, e ∈ preserveZero η :=
    swaps_generate _ (hu.zero_hop (by norm_num) hk)
  have hh : ∀ τ, η τ = wavePhase (fun i => (Torus.sign i:ℂ)) τ * (ψ τ - c*φ τ) := by
    intro τ
    simp only [η,Torus.switch,phased,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hz : η σ = 0 := by rw [hh,show c * φ σ = ψ σ from div_mul_cancel₀ _ hσ,sub_self,mul_zero]
  have hp : ψ = c • φ := by
    funext τ
    change ψ τ = c * φ τ
    by_cases ha : allowed τ
    · have hx := exchange_zero hi hz ((h.balance σ hσ).trans ha.symm)
      rw [hh] at hx
      have hn : wavePhase (fun i => (Torus.sign i:ℂ)) τ ≠ 0 :=
        norm_ne_zero_iff.mp ((wavePhase_norm _ Torus.sign_norm τ).trans_ne one_ne_zero)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hn)
    rw [not_ne_iff.mp (mt (g.balance τ) ha),not_ne_iff.mp (mt (h.balance τ) ha),mul_zero]
  refine ⟨c,?_,hp⟩
  simpa only [hp,mass_smul,h.unit,mul_one] using g.unit

theorem excess_nn (he : Even (L+3)) (v : Wave X) : 0 ≤ excess v := by
  simpa [val,Infrared.diff] using source he false (fun _ => 0) v

theorem excess_scale (c : ℂ) (v : Wave X) :
    excess (c • v) = ‖c‖^2 * excess v := by
  rw [excess,Torus.heisForm,ev_scale,mass_smul,Complex.smul_re,smul_eq_mul,excess,Torus.heisForm]
  ring

theorem normalized (v : Wave X) (hv : ZeroSpin v) (hz : excess v = 0) (hh : v ≠ 0) :
    ∃ (c : ℂ) (φ : Wave X), Ground φ ∧ φ = c • v ∧ ‖c‖^2 * mass v = 1 := by
  obtain ⟨c,hc⟩ := normalize_wave v (Electron.mass_pos hh)
  refine ⟨c,_,⟨hc,by rw [excess_scale,hz,mul_zero],?_⟩,rfl,(mass_smul _ _).symm.trans hc⟩
  exact fun σ h => hv σ (fun e => h (by simp [e]))

theorem val_unique (he : Even (L+3)) (h : Ground φ) (v : Wave X)
    (hv : ZeroSpin v) (hz : excess v = 0) (f : Config X → ℝ) :
    val v f = mass v * val φ f := by
  by_cases hh : v = 0
  · subst v
    simp [val,mass]
  obtain ⟨c,w,hw,hc,hv⟩ := normalized v hv hz hh
  obtain ⟨d,hd,hd'⟩ := h.phase he hw
  have ht := congrArg (fun ψ => val ψ f) (hc.symm.trans hd')
  rw [val_scale,val_scale,hd,one_mul] at ht
  rw [← ht,mul_left_comm,← mul_assoc,hv,one_mul]

end Reference
end Hubbard

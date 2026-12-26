module

public import Hubbard.PatchExcess
public import Hubbard.Axes
public import Hubbard.Ordered

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY hiding energy
open scoped Matrix ComplexConjugate
namespace Hubbard
open Fermion Electron Transverse
namespace LocalTurn
namespace Patch
variable {ι : Type} {F : Finset ι} {L T : ℕ} {x : ι → Site L} {i j : ι}
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {he : Even (L+3)} {h : ι → Site L → ℝ} {c : ι → ℝ} {m r : ℝ}
  {ψ φ : Ket (Site L)}
local notation "Γ" => squareBox he

theorem log_lower (ht : 4 ≤ T) : 1 ≤ Real.log (T:ℝ) := by
  have hh : (4:ℝ) ≤ T := by exact_mod_cast ht
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])

theorem steps_le (ht : 4 ≤ T) : (steps T:ℝ) ≤ 80 * Real.log (T:ℝ) := by
  have hl := log_lower ht
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have ha : 1 ≤ (area T)^3 := by
    have hh : (4:ℝ) ≤ T := by exact_mod_cast ht
    apply one_le_pow₀
    unfold area
    nlinarith
  apply (Nat.ceil_lt_add_one (Real.log_nonneg ha)).le.trans
  rw [Real.log_pow,area,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 25)]

def principal (m : ℝ) :=
  2 * (8*80^2*(122*m+1088)*100 + 72*(122*m+4096) + 4*(122*m) + 104)/122

def nextFee (T : ℕ) (m : ℝ) :=
  (4 * chargeCost (area T*4) (area T) (allowance (122*m) (area T)) +
    refCost (refSide T) (122*m))/122

def reserve (B : ℕ) (m : ℝ) := ∑ t ∈ range (B+1), |nextFee t m|

theorem principal_pos (hm : 0 ≤ m) : 0 < principal m := by unfold principal; positivity

theorem reserve_nn (B : ℕ) (m : ℝ) : 0 ≤ reserve B m :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem fee_le {B : ℕ} (ht : 4 ≤ T) (hb : T ≤ B) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    fee T m r ≤ principal m * (Real.log T)^2 + reserve B m * r := by
  have hs : (steps T:ℝ)^2 ≤ (80*Real.log T)^2 :=
    pow_le_pow_left₀ (by positivity) (steps_le ht) _
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ 122*m + 1088 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ (log_lower ht) (n:=2))
    (show 0 ≤ 72*(122*m+4096)+4*(122*m)+104 by positivity)
  have h₃ : nextFee T m ≤ reserve B m := by
    exact (le_abs_self _).trans (single_le_sum (fun t _ => abs_nonneg (nextFee t m))
      (mem_range.mpr (Nat.lt_succ_of_le hb)))
  have hd := mul_le_mul_of_nonneg_right h₃ hr
  unfold nextFee at hd
  unfold fee overhead patchCost compareCost screenCost principal
  linarith only [h₁,h₂,hd]

open Electron.Record
variable {a : ℝ × ℝ × ℝ} {u t : ℝ}

def momentField (φ : Ket Y) (a : ℝ × ℝ × ℝ) (v : Y → ℝ) :=
  ∑ y, v y * Torus.sign y * (ev φ (Mixed.localSpin ω y a)).re

theorem axis_change (he : Even (L+3)) (φ : Ket Y) (hf : Half ω φ) (ha : Direction a)
    (t u : ℝ) :
    ∃ χ : Ket Y, Half ω χ ∧ mass χ = mass φ ∧
      energy (squareBox he) ω t u χ = energy (squareBox he) ω t u φ ∧
      ∀ v, fieldValue χ v = momentField φ a v := by
  obtain ⟨θ,ϕ,hx,hy,hz⟩ := ha.polar
  let U := rotateSpin ω θ ϕ
  have hg : IsGate U := rotateSpin_gate ω θ ϕ
  refine ⟨U *ᵥ φ,(Gate.eigen hg _ _ _).mpr (by rwa [hg.fixed (Canonical.rotate_total ω θ ϕ)]),
    act_norm hg φ,?_,?_⟩
  · rw [Electron.energy,ev_post,show Uᴴ * H (squareBox he) ω t u * U = _ from
      hg.fixed (Canonical.rotate_H (squareBox he) ω t u θ ϕ)]
    rfl
  intro v
  refine sum_congr rfl fun y _ => ?_
  have h : Uᴴ * sz ω y * U = Mixed.localSpin ω y a := by
    rw [show Uᴴ * sz ω y * U = _ from rotateSpin_z ω θ ϕ y,hx,hy,hz]
    rfl
  rw [ev_post,h]

theorem cost_units (hu : 0 < u) (hf : Half ω φ) :
    cost he (t/u) ψ φ = (energy Γ ω t u φ - energy Γ ω t u ψ) / u := by
  have hw : (ev φ (centered Γ ω (t/u) 1)).re = energy Γ ω (t/u) 1 φ := by
    rw [Electron.energy,ev,ev,centered_half _ _ _ hf]
  rw [cost,hw,Cube.Rates.energy_units _ _ _ hu,Cube.Rates.energy_units _ _ _ hu,sub_div]

theorem Packed.physical (hp : Packed F x T) (ht : 0 < T) (hL : Wide L (2*T))
    (hm : 0 ≤ m) (ht' : 0 < t) (hu : 0 < u)
    (hh : ∀ i ∈ F, ∀ y, |h i y| ≤ m)
    (hc : ∀ i ∈ F, Tile.Charged he (Halo.box (x i) T) (h i) (c i))
    (hg : Ground Γ ω t u ψ) (hn : mass φ = 1) (hf : Half ω φ) (ha : Direction a) :
    t^2/u * ((∑ i ∈ F, momentField φ a (h i)) - 122 * (∑ i ∈ F, c i) -
      F.card * fee T m (t/u)) ≤ energy Γ ω t u φ - energy Γ ω t u ψ := by
  obtain ⟨χ,hχ,h₁,h₂,h₃⟩ := axis_change he φ hf ha t u
  have hb := hp.estimate ht hL hm (div_pos ht' hu) hh hc (Cube.Rates.normalize hu hg) (h₁.trans hn)
  rw [cost_units hu hχ,h₂] at hb
  simp only [h₃] at hb
  rw [le_div_iff₀ hu] at hb
  refine le_trans (le_of_eq ?_) hb
  field_simp

end Patch
end LocalTurn
end Hubbard

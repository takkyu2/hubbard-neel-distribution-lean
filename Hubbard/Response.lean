module

public import Hubbard.Propagation
public import Hubbard.EnergyDensity

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard

open XY.Square Electron Finset
namespace Infrared

variable {M Y : Type} [Fintype M] [Fintype Y]

def parts (u : M ↪ Y) : Finset (Config (Exterior u)) := univ

theorem split_mass (u : M ↪ Y) (ψ : Wave Y) :
    ∑ τ ∈ parts u, mass (XY.slice u ψ τ) = mass ψ := mass_slice u ψ

theorem split_exchange (u : M ↪ Y) (ψ : Wave Y) (i j : M) :
    ∑ τ ∈ parts u, (ev (XY.slice u ψ τ) (Torus.exchange i j)).re =
      (ev ψ (Torus.exchange (u i) (u j))).re := by
  unfold parts
  have hp (x y : M) : pair (pureMoments ψ) (u x) (u y) =
      ∑ τ, pair (pureMoments (XY.slice u ψ τ)) x y := by
    change (pureMoments ψ (relabel u [(x,true),(y,false)])).re = _
    rw [pure_slice,Complex.re_sum]
    rfl
  have hj : joint (pureMoments ψ) (u i) (u j) =
      ∑ τ, joint (pureMoments (XY.slice u ψ τ)) i j := by
    change (pureMoments ψ (relabel u [(i,true),(i,false),(j,true),(j,false)])).re = _
    rw [pure_slice,Complex.re_sum]
    rfl
  simp only [Torus.exchange_form,sum_add_distrib,sum_sub_distrib,← sum_div,
    mass_slice,hp,hj]

def reduced (u : M ↪ Y) (ψ : Wave Y) (hn : mass ψ = 1) : Law (Config M) where
  E := {
    toFun f := (born ψ hn).E (fun σ => f (σ ∘ u))
    map_add' _ _ := Law.add _ _ _
    map_smul' _ _ := Law.mul _ _ _ }
  mon := fun _ _ h => (born ψ hn).mon (fun σ => h (σ ∘ u))
  unit := (born ψ hn).unit

theorem split_val (u : M ↪ Y) (ψ : Wave Y) (hn : mass ψ = 1) (f : Config M → ℝ) :
    ∑ τ ∈ parts u, val (XY.slice u ψ τ) f = (reduced u ψ hn).E f := by
  unfold parts
  change _ = ∑ σ, ‖ψ σ‖^2 * f (σ ∘ u)
  rw [sum_slice u]
  have he (τ : Config (Exterior u)) (σ : Config M) : (glue u τ σ) ∘ u = σ :=
    funext fun i => glue_in u τ σ i
  simp only [val,XY.slice,he]

variable {L : ℕ} {I : Type} [Fintype I] [Nonempty I]
local notation "X" => Site L
local notation "N" => XY.volume L
local notation "C" => (Fintype.card I : ℝ)

theorem split_excess (ψ : Ket X) (hn : mass ψ = 1) :
    ∑ τ ∈ parts (up X), excess (XY.slice (up X) ψ τ) =
      N * (heisEnergy (Box.mean ψ) - Torus.heisMinimum L) := by
  have hh (i j : X) := split_exchange (up X) ψ i j
  simp only [excess,sum_sub_distrib,← mul_sum,split_mass (up X) ψ,hn,mul_one,mul_sub,Box.energy ψ hn]
  rw [mul_comm (Torus.heisMinimum L)]
  simp only [Torus.heisForm,Torus.heis,ev_sum,Complex.re_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s:=parts (up X)) (t:=univ (α:=Bool))]
  simp only [hh]

def K (ρ : Law (Config X)) (tiles : I ↪ X) (z : X) :=
  ρ.E (fun σ => kernel tiles σ z) / N

def ShiftBound (ρ : Law (Config X)) (y : ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (u : J ↪ X) (z : X) (a : Bool),
    K ρ u z - K ρ u (z + project L (step a)) ≤
      10 * (1/(Fintype.card J : ℝ) + y)

theorem response_total (he : Even (L+3)) (ψ : Ket X) (hn : mass ψ = 1)
    (tiles : I ↪ X) (z : X) (a : Bool) (r : ℝ) :
    let ρ := reduced (up X) ψ hn
    r/C * (K ρ tiles z - K ρ tiles (z+project L (step a))) ≤
      heisEnergy (Box.mean ψ) - Torus.heisMinimum L + (8+r^2)/C^2 := by
  intro ρ
  have h := sum_le_sum (s:=parts (up X)) fun τ _ =>
    propagation tiles he a z r (XY.slice (up X) ψ τ)
  rw [← mul_sum,sum_sub_distrib,split_val (up X) ψ hn,split_val (up X) ψ hn,sum_add_distrib,
    split_excess ψ hn,← mul_sum,split_mass (up X) ψ,hn,mul_one] at h
  unfold K ρ
  rw [← sub_div,← mul_div_assoc,div_le_iff₀ (volume_pos L)]
  linarith only [h]

private theorem optimize {v y d c : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (hd : d ≤ y^2)
    (h : ∀ r : ℝ, r/c*v ≤ d + (8+r^2)/c^2) : v ≤ 10*(1/c+y) := by
  have hp : 0 < 1/c+y := by positivity
  have he : (1+c*y)/c = 1/c+y := by field_simp
  have hh := h (1+c*y)
  rw [he,add_div,← div_pow,he] at hh
  have h₁ : y^2 ≤ (1/c+y)^2 :=
    pow_le_pow_left₀ hy (le_add_of_nonneg_left (by positivity)) _
  have h₂ : 8/c^2 ≤ 8*(1/c+y)^2 := by
    have hs := pow_le_pow_left₀ (show 0 ≤ 1/c by positivity) (le_add_of_nonneg_right hy) 2
    rw [div_pow,one_pow] at hs
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 8)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hd,hh,h₁,h₂]

theorem response_bound (he : Even (L+3)) (ψ : Ket X) (hn : mass ψ = 1)
    {y : ℝ} (hy : 0 ≤ y) (hd : heisEnergy (Box.mean ψ) - Torus.heisMinimum L ≤ y^2) :
    ShiftBound (reduced (up X) ψ hn) y := by
  intro J _ _ tiles z a
  exact optimize card_pos hy hd (response_total he ψ hn tiles z a)

end Infrared
end Hubbard

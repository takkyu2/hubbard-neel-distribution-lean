module

public import Hubbard.PatchSum

@[expose] public section
noncomputable section
open Classical Filter Topology XY Finset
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

theorem base_hamiltonian (r : ℝ) :
    network Γ 1 (fun _ _ => r) 0 0 = -centered Γ ω r 1 := by
  rw [centered_form]
  simp [network,energyAt,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem at_zero (hg : Ground Γ ω r 1 ψ) :
    uniformP Γ r 1 0 0 = -energy Γ ω r 1 ψ := by
  apply (network_peak ..).unique
  rw [base_hamiltonian]
  refine ⟨?_,ψ,hg.1,?_⟩
  · have h := hg.centered_psd (by norm_num)
    rw [neg_smul,neg_sub_neg,← Complex.coe_smul]
    exact h
  rw [Matrix.neg_mulVec,Complex.ofReal_neg,neg_smul,centered_half _ _ _ hg.2.1,hg.eigen]

def cost (he : Even (L+3)) (r : ℝ) (ψ φ : Ket Y) :=
  (ev φ (centered (squareBox he) ω r 1)).re - energy (squareBox he) ω r 1 ψ

def fieldValue (φ : Ket Y) (v : Y → ℝ) :=
  ∑ y, v y * Torus.sign y * (ev φ (sz ω y)).re

theorem reward (h : ι → Y → ℝ) (F : Finset ι) (hg : Ground Γ ω r 1 ψ) (hn : mass φ = 1) :
    r^2 * ∑ i ∈ F, fieldValue φ (h i) ≤ cost he r ψ φ +
      Transverse.variation Γ r 1 (scaled r (∑ i ∈ F, staggerField (h i))) 0 0 := by
  let v := scaled r (∑ i ∈ F, staggerField (h i))
  have hd := network_field_diff Γ 1 (fun _ _ => r) v 0 0 0 φ
  have hh : (ev φ (-centered Γ ω r 1)).re = -(ev φ (centered Γ ω r 1)).re := by
    simp [ev,Matrix.neg_mulVec,Finset.sum_neg_distrib]
  rw [ev_sub,Complex.sub_re,base_hamiltonian,hh] at hd
  have hh' : (∑ y, ((v y - (0:Y → ℝ) y)*(ev φ (Zsite y)).re +
      ((0:Y → ℝ) y - (0:Y → ℝ) y)*(ev φ (Xsite Γ y)).re)) =
      r^2 * ∑ i ∈ F, fieldValue φ (h i) := by
    simp only [v,scaled,Pi.zero_apply,sub_zero,zero_mul,add_zero,Finset.sum_apply,
      fieldValue,Zeq,ev_smul]
    rw [sum_comm (s:=F),mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [staggerField]
    ring
  rw [hh'] at hd
  rw [cost,Transverse.variation,at_zero hg]
  have hh'' : (ev φ (network Γ 1 (fun _ _ => r) v 0)).re ≤ uniformP Γ r 1 v 0 :=
    (network_peak ..).test hn
  linarith only [hd,hh'']

theorem magnify {v : Y → ℝ} {A : Finset Y} {b : ℝ} (hc : Tile.Charged he A v b) :
    Tile.Charged he A (fun y => 122*v y) (122^2*b) := by
  refine ⟨fun y hy => by simp [hc.1 y hy],?_⟩
  intro z
  have hl : (∑ i, 122 * v i * z i) = 122^2 * ∑ i, v i * (z i / 122) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hr : (∑ i ∈ A, Tile.strain he z i) =
      122^2 * ∑ i ∈ A, Tile.strain he (fun y => z y/122) i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Tile.strain,Tile.strain,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hl,hr]
  linarith only [hc.2 (fun y => z y/122)]

def fee (T : ℕ) (m r : ℝ) := overhead T (122*m) r / 122

theorem Packed.estimate (hp : Packed F x T) (ht : 0 < T) (hL : Wide L (2*T))
    (hm : 0 ≤ m) (hr : 0 < r)
    (hu : ∀ i ∈ F, ∀ y, |h i y| ≤ m)
    (hc : ∀ i ∈ F, Tile.Charged he (Halo.box (x i) T) (h i) (c i))
    (hg : Ground Γ ω r 1 ψ) (hn : mass φ = 1) :
    r^2 * ((∑ i ∈ F, fieldValue φ (h i)) - 122 * (∑ i ∈ F, c i) -
      F.card * fee T m r) ≤ cost he r ψ φ := by
  let g := fun i y => 122*h i y
  let a := fun i => r^2 * fieldValue φ (g i) - r^2 * (122^2*c i + overhead T (122*m) r)
  have hs : ∀ J ⊆ F, Spaced J x T → ∑ i ∈ J, a i ≤ cost he r ψ φ := by
    intro J hj hs
    have hm' : 0 ≤ 122*m := by positivity
    have hu' : ∀ i ∈ J, ∀ y, |g i y| ≤ 122*m := by
      intro i hi y
      rw [show g i y = 122*h i y from rfl,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<122)]
      exact mul_le_mul_of_nonneg_left (hu i (hj hi) y) (by norm_num)
    have hr' := (hs.change ht hL hm' hr hu' (fun i hi => magnify (hc i (hj hi)))).2
    simp only [a,sum_sub_distrib,← mul_sum]
    linarith only [reward g J hg hn,hr']
  have hw := hp.score ht hs
  have hx (i : ι) : fieldValue φ (g i) = 122 * fieldValue φ (h i) := by
    rw [fieldValue,fieldValue,mul_sum]
    exact sum_congr rfl fun y _ => by dsimp [g]; ring
  simp only [a,hx,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hw
  unfold fee
  linarith only [hw]

end Patch
end LocalTurn
end Hubbard

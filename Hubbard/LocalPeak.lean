module

public import Hubbard.SiteGain

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open Fermion
namespace Transverse
variable {M : Type} [Fintype M] (o : Order M)
    {i j : M} {X Y : Op M} {z w : ℂ} {p q : M → ℂ}

open Electron Electron.Record Electron.Charge Electron.Exchange
open scoped ComplexOrder Matrix.Norms.L2Operator
local notation "ω" => spinOrder M
variable (Λ : Electron.Lattice M) {i j k : M} {F G : Operator M} {r u : ℝ}

variable {K : Edge M → Bool → ℝ} {v a : M → ℝ} {ψ : Ket M} {p B : ℝ}

def fee (ψ : Ket M) (r u : ℝ) (i : M) :=
  u/16 * (ev ψ (bad i)).re + 1024 * (r^2/u)

theorem rail_cost (hn : mass ψ = 1) (hu : 0 < u) {d : ℝ} (hd : |d| ≤ 2*r)
    (h : i ≠ j) (b : Bool) :
    d * (ev ψ (link ω i j b)).re ≤ fee ψ r u i / 2 := by
  have ht := Cut.flip_cost ψ (half_pos hu) d (link_flip h b)
    (link_adj ω i j b) (Bound.link_le ω i j b)
  rw [hn,mul_one] at ht
  have hk : d^2 / (u/2) ≤ (2*r)^2 / (u/2) :=
    div_le_div_of_nonneg_right (by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg d) hd 2)
      (half_pos hu).le
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans
    (ht.trans ?_)
  have he : (2*r)^2 / (u/2) = 8 * (r^2 / u) := by ring
  rw [he] at hk
  unfold fee
  linarith

theorem corridor_price (e : Edge M) (hn : mass ψ = 1) (hu : 0 < u)
    (hk : ∀ d, |K e d| ≤ 2*r) :
    (ev ψ (corridor Λ K e)).re ≤ fee ψ r u e.1 ∧
      (ev ψ (corridor Λ K e)).re ≤ fee ψ r u (tip Λ e) := by
  have hd : e.1 ≠ tip Λ e := Λ.ne e.1 e.2
  simp only [corridor,Fintype.sum_bool,ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul]
  constructor
  · linarith only [rail_cost hn hu (hk true) hd true,rail_cost hn hu (hk false) hd false]
  have he (b : Bool) : link ω e.1 (tip Λ e) b = link ω (tip Λ e) e.1 b := by
    rw [link,link,add_comm]
  rw [he,he]
  linarith only [rail_cost hn hu (hk true) hd.symm true,rail_cost hn hu (hk false) hd.symm false]

def Four (Λ : Electron.Lattice M) :=
  ∀ f : M → ℝ, ∑ e : Edge M, (f e.1 + f (tip Λ e)) = 4 * ∑ i, f i

theorem four_square {L : ℕ} (he : Even (L+3)) : Four (squareBox he) := endpoints he

variable {Λ}

theorem incident_price (hΛ : Four Λ) (hn : mass ψ = 1) (hu : 0 < u)
    (hk : ∀ e d, |K e d| ≤ 2*r) (i : M) :
    (ev ψ (incident Λ K i)).re ≤ 4 * fee ψ r u i := by
  let f (j : M) := if i=j then fee ψ r u i else 0
  have he : ∑ e : Edge M, (f e.1 + f (tip Λ e)) = 4 * fee ψ r u i := by
    rw [hΛ];simp [f]
  have hf (j : M) : 0 ≤ f j := by
    have hx := proj_nn ψ (bad_adj i) (bad_sq i)
    unfold f fee
    split <;> positivity
  rw [← he,incident,ev_sum,Complex.re_sum]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨hl,hr⟩ := corridor_price Λ e hn hu (hk e)
  split
  next h =>
    rcases h with h|h
    · apply le_add_of_le_of_nonneg _ (hf _)
      rw [show f e.1 = fee ψ r u e.1 by simp [f,h]]
      exact hl
    apply le_add_of_nonneg_of_le (hf _)
    rw [show f (tip Λ e) = fee ψ r u (tip Λ e) by simp [f,h]]
    exact hr
  simpa [ev] using add_nonneg (hf e.1) (hf (tip Λ e))

theorem local_peak (hΛ : Four Λ) (hu : 0 < u) (hk : ∀ e d, |K e d| ≤ 2*r)
    (h : Peak (network Λ u K v a) p) (hn : mass ψ = 1)
    (he : (ev ψ (network Λ u K v a)).re = p) (i : M) :
    u/4 * (ev ψ (bad i)).re + a i * (1-(ev ψ (Xsite Λ i)).re) ≤
      |v i| + 4096 * (r^2/u) := by
  have hv : v i * (ev ψ (Zsite i)).re ≤ |v i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Zle i hn)
  have hc := incident_price hΛ hn hu hk i
  unfold fee at hc
  linarith only [hv,hc,site_gain Λ u K v a h hn he i]

theorem link_peak (hΛ : Four Λ) (hu : 0 < u) (hk : ∀ e d, |K e d| ≤ 2*r)
    (h : Peak (network Λ u K v a) p) (hn : mass ψ = 1)
    (he : (ev ψ (network Λ u K v a)).re = p)
    (hi : i ≠ j) (ha : 0 ≤ a i) (b : Bool) :
    r * (ev ψ (link ω i j b)).re ≤ |v i| + 1088 * (r^2/u) := by
  have hc := Cut.flip_cost ψ hu r (link_flip hi b) (link_adj ω i j b) (Bound.link_le ω i j b)
  rw [hn,mul_one] at hc
  have hh : 0 ≤ a i * (1-(ev ψ (Xsite Λ i)).re) := by
    exact mul_nonneg ha (by linarith [XZle Λ i hn,sq_nonneg (ev ψ (Zsite i)).re])
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans
  linarith only [hh,hc,local_peak hΛ hu hk h hn he i,abs_nonneg (v i)]

theorem pinned_Z (hΛ : Four Λ) (hu : 0 < u) (hk : ∀ e d, |K e d| ≤ 2*r)
    (h : Peak (network Λ u K v a) p) (hn : mass ψ = 1)
    (he : (ev ψ (network Λ u K v a)).re = p)
    (i : M) (ha : 0 ≤ a i) :
    a i * (ev ψ (Zsite i)).re^2 ≤ 2*(|v i| + 4096 * (r^2/u)) := by
  linarith only [mul_le_mul_of_nonneg_left (XZle Λ i hn) ha,local_peak hΛ hu hk h hn he i,
    mul_nonneg hu.le (proj_nn ψ (bad_adj i) (bad_sq i))]

end Transverse
end Hubbard

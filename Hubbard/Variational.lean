module

public import Hubbard.Taylor
public import Hubbard.Single

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he


local notation "A" => sum G (gen o)
local notation "T" => hopping G o
local notation "C" => sum G (excite o)
local notation "D" => doublons o

def gain (G' : Lattice X) (p : Ordering X) (φ : Ket X) :=
  (ev φ (bracket (sum G' (excite p)) (sum G' (gen p)))).re / 2

def perBox (L : ℕ) : ℝ := 524288 * (Fintype.card (Site L):ℝ)

theorem perBox_nn : 0 ≤ perBox L := by unfold perBox; positivity

theorem defect_comm : ‖bracket (bracket (bracket D A) A) A‖ ≤ perBox L := by
  rw [D_sum_gen]
  exact double_bound he o (excite o) (excite_built o) (excite_norm o)

theorem hop_comm : ‖bracket (bracket T A) A‖ ≤ perBox L := by
  rw [← sum_transfer]
  exact double_bound he o (transfer o) (transfer_built o) (fun i j =>
    (transfer_norm o i j).trans (by norm_num))

variable {φ ψ : Ket (Site L)}

private theorem lower_real {f d a c q k : ℝ}
    (hp : 0 ≤ f) (hb : |f - d + a*c - a^2/2*q| ≤ k*a^3) :
    0 ≤ d - a*c + a^2*(q/2) + k*a^3 := by linarith [(abs_le.mp hb).2]

private theorem upper_real {f g r q k : ℝ}
    (hr : 0 ≤ r) (hd : |f - 0 - r*0 - r^2/2*q| ≤ k*r^3)
    (ht : |g - 0 - r*q| ≤ k*r^2) : f-r*g ≤ -(r^2)*(q/2) + 2*k*r^3 := by
  linarith only [(abs_le.mp hd).2,mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hr]

theorem lower_term (hn : mass ψ = 1) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (ev ψ D).re - a * (ev ψ C).re + a^2 * gain G o ψ + perBox L * a^3 := by
  have hb := Flow.reverse_second hn (sum_gen_adj o G) D (defect_comm he o) a ha
  rw [D_sum_gen] at hb
  have hp : 0 ≤ Flow.obs ψ (-A) D a := D_nonneg o _
  exact lower_real hp hb

theorem upper_term (hn : mass φ = 1) (hs : Single φ) {r : ℝ} (hr : 0 ≤ r) :
    Flow.obs φ A D r - r * Flow.obs φ A T r ≤
      -(r^2) * gain G o φ + 2 * perBox L * r^3 := by
  have hd := Flow.second hn (sum_gen_adj o G) D (defect_comm he o) r hr
  rw [kill_ev (hs.D o),killed (D_adj o) (hs.D o),D_sum_gen,Complex.zero_re] at hd
  have ht := Flow.first hn (sum_gen_adj o G) T (hop_comm he o) r hr
  rw [hs.T o G,hs.comm o G,Complex.zero_re] at ht
  exact upper_real hr hd ht

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he


local notation "A" => sum G (gen o)
local notation "T" => hopping G o
local notation "C" => sum G (excite o)
local notation "D" => doublons o

variable {φ ψ : Ket (Site L)} {t u : ℝ}

theorem trial_half (hs : Single φ) (r : ℝ) : Half o (Flow.U A r *ᵥ φ) := by
  rw [Half,Gate.eigen (Flow.gate (sum_gen_adj o G) r),Flow.stay (sum_gen_adj o G)
    (sub_eq_zero.mpr (N_sum_gen o G).symm.eq)]
  exact hs.half o

theorem trial_scaled (hg : Ground G o t u ψ) (hu : 0 < u)
    (hn : mass φ = 1) (hs : Single φ) (r : ℝ) (hr : t / u = r) :
    (ev ψ D).re - r * (ev ψ T).re ≤ Flow.obs φ A D r - r * Flow.obs φ A T r := by
  have hc (χ : Ket (Site L)) : energy G o t u χ = u * ((ev χ D).re - r * (ev χ T).re) := by
    rw [energy_eq,← hr]
    field_simp
    ring
  have h := hg.2.2 _ ((act_norm (Flow.gate (sum_gen_adj o G) r) φ).trans hn)
    (trial_half he o hs r)
  rw [hc,hc] at h
  exact le_of_mul_le_mul_left h hu

theorem compare_scaled (hg : Ground G o t u ψ) (ht : 0 < t) (hu : 0 < u)
    (hn : mass φ = 1) (hs : Single φ) (r : ℝ) (hr : t / u = r) :
    (1 - 32*r) * (ev ψ D).re - r * (ev ψ C).re ≤
      -(r^2) * gain G o φ + 2 * perBox L * r^3 := by
  have hp : 0 ≤ r := hr ▸ (div_nonneg ht.le hu.le)
  have hd := (Complex.re_le_norm _).trans (rest_total he o hg.1 hg.2.1)
  rw [ev_sub,Complex.sub_re] at hd
  have hb := (trial_scaled he o hg hu hn hs r hr).trans (upper_term he o hn hs hp)
  linarith only [hb,mul_le_mul_of_nonneg_left hd hp]

end Exchange
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]


namespace Exchange

variable {L : ℕ} (he : Even (L+3)) (o : Ordering (Site L))
local notation "G" => squareBox he


local notation "A" => sum G (gen o)
local notation "T" => hopping G o
local notation "C" => sum G (excite o)
local notation "D" => doublons o

variable {φ ψ : Ket (Site L)} {t u : ℝ}

private theorem balance {d c k r b v w : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (h1 : 0 ≤ d - (r/b)*c + (r/b)^2*v + k*(r/b)^3)
    (h2 : b*d - r*c ≤ -(r^2)*w + 2*k*r^3) :
    b*w ≤ v + 4*k*r := by
  have hp : 0 < b := by linarith
  have h3 : 0 ≤ b * (b*d - r*c) + r^2*v + k*r^3/b := by
    have he : b^2 * (d - (r/b)*c + (r/b)^2*v + k*(r/b)^3) =
        b * (b*d - r*c) + r^2*v + k*r^3/b := by field_simp
    rw [← he]
    exact mul_nonneg (sq_nonneg _) h1
  have h4 : k*r^3/b ≤ 2*k*r^3 := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ k*r^3 by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h2 hp.le,
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ k*r^3 by positivity)]

theorem variational (hg : Ground G o t u ψ) (ht : 0 < t) (hu : 0 < u)
    (hr : t/u ≤ 1/64) (hn : mass φ = 1) (hs : Single φ) :
    (1 - 32*(t/u)) * gain G o φ ≤ gain G o ψ + 4 * perBox L * (t/u) := by
  have hp : 0 < t/u := div_pos ht hu
  have hb : 1/2 ≤ 1 - 32*(t/u) := by linarith
  exact balance hp perBox_nn hb (by linarith)
    (lower_term he o hg.1 (div_nonneg hp.le (by linarith)))
    (compare_scaled he o hg ht hu hn hs _ rfl)

end Exchange
end Hubbard.Electron

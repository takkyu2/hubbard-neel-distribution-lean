module

public import Hubbard.Parity

@[expose] public section
noncomputable section
open Classical Filter Topology XY NormedSpace
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {M : Type} [Fintype M]
namespace Flow



theorem third {ψ : Wave M} {A : Op M} (hn : mass ψ = 1) (ha : Aᴴ = -A)
    (B : Op M) {C : ℝ} (hb : ‖bracket (bracket (bracket (bracket B A) A) A) A‖ ≤ C)
    (t : ℝ) (ht : 0 ≤ t) :
    |obs ψ A B t - (ev ψ B).re - t * (ev ψ (bracket B A)).re -
      t^2 / 2 * (ev ψ (bracket (bracket B A) A)).re -
      t^3 / 6 * (ev ψ (bracket (bracket (bracket B A) A) A)).re| ≤ C * t^4 := by
  let b := (ev ψ B).re
  let c := (ev ψ (bracket B A)).re
  let d := (ev ψ (bracket (bracket B A) A)).re
  let e := (ev ψ (bracket (bracket (bracket B A) A) A)).re
  apply remainder (f:=fun s => obs ψ A B s - b - s*c - s^2/2*d - s^3/6*e)
    (g:=fun s => obs ψ A (bracket B A) s - c - s*d - s^2/2*e)
    _ _ ((norm_nonneg _).trans hb) 3 (fun s => second hn ha _ hb s) t ht
  · intro s
    have hd : HasDerivAt (fun r : ℝ => r^2/2*d) (s*d) s := by
      convert (((hasDerivAt_id' s).pow 2).div_const 2).mul_const d using 1
      norm_num
    have he : HasDerivAt (fun r : ℝ => r^3/6*e) (s^2/2*e) s := by
      convert (((hasDerivAt_id' s).pow 3).div_const 6).mul_const e using 1
      ring
    simpa only [one_mul] using!
      ((((derivative ψ ha B s).sub_const b).sub ((hasDerivAt_id' s).mul_const c)).sub hd).sub he
  simp [initial,b]

end Flow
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
local notation "Y" => Site L


local notation "A" => sum G (gen o)
local notation "T" => hopping G o
local notation "C" => sum G (excite o)
local notation "D" => doublons o
variable {ψ φ : Ket (Site L)} {r p : ℝ}



private theorem collect {e f d c t g j k h q p v r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/64) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hd : |e - d - r*c - r^2/2*g - r^3/6*j| ≤ q*r^4)
    (ht : |f - t - r*h - r^2/2*k| ≤ q*r^3)
    (hj : |j| ≤ 1048576*v*p) (hk : |k| ≤ 1048576*v*p)
    (hh : |h - g| ≤ 6144*v*p) :
    |e - r*f - (d - r*(t-c) - r^2*(g/2))| ≤ 32768*v*p*r^2 + 2*q*r^4 := by
  have hl := mul_le_mul_of_nonneg_left hr' (show 0 ≤ v*p*r^2 by positivity)
  have hx : 0 ≤ v*p*r^2 := by positivity
  rw [abs_le] at hd ⊢
  constructor <;> linarith only [hd,hl,hx,
    mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hr,
    mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hr,
    mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (sq_nonneg r),
    mul_le_mul_of_nonneg_left (abs_le.mp hh).2 (sq_nonneg r),
    mul_le_mul_of_nonneg_left (abs_le.mp hj).1 (show 0 ≤ r^3 by positivity),
    mul_le_mul_of_nonneg_left (abs_le.mp hj).2 (show 0 ≤ r^3 by positivity),
    mul_le_mul_of_nonneg_left (abs_le.mp hk).1 (show 0 ≤ r^3 by positivity),
    mul_le_mul_of_nonneg_left (abs_le.mp hk).2 (show 0 ≤ r^3 by positivity)]



def turned (L' : Lattice X) (o' : Ordering X) (ψ' : Ket X) (x : ℝ) :=
  Flow.obs ψ' (sum L' (gen o')) (doublons o') x -
    x * Flow.obs ψ' (sum L' (gen o')) (hopping L' o') x

theorem expansion (hs : Sparse ψ p) (hn : mass ψ = 1) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hr' : r ≤ 1/64) :
    |turned G o ψ r - ((ev ψ D).re - r*(ev ψ (T-C)).re - r^2*gain G o ψ)| ≤
      32768*XY.volume L*p*r^2 + 2*quartic L*r^4 := by
  have hc := quad_bound he (odd_excite o) (odd_gen o) (odd_gen o)
  have hd' : ‖bracket (bracket (bracket (bracket D A) A) A) A‖ ≤ quartic L := by
    rw [D_sum_gen]; exact hc
  have hd := Flow.third hn (sum_gen_adj o G) D hd' r hr
  rw [D_sum_gen] at hd
  have hj := triple_small he (odd_excite o) (odd_gen o) (odd_gen o) hs hn hp
  have ht := quad_bound he (odd_transfer o) (odd_gen o) (odd_gen o)
  have hk := triple_small he (odd_transfer o) (odd_gen o) (odd_gen o) hs hn hp
  rw [sum_transfer] at ht hk
  have ht' := Flow.second hn (sum_gen_adj o G) T ht r hr
  have hh := rest_small he (o:=o) hs hn hp
  rw [show bracket (T-C) A = bracket T A - bracket C A by unfold bracket; noncomm_ring,
    ev_sub,Complex.sub_re] at hh
  rw [turned,ev_sub,Complex.sub_re,gain]
  exact collect hr hr' hp (volume_pos _).le hd ht' hj hk hh



theorem turned_upper (hφ : mass φ = 1) (hs : Single φ)
    (hr : 0 ≤ r) (hr' : r ≤ 1/64) :
    turned G o φ r ≤ -(r^2)*gain G o φ + 2*quartic L*r^4 := by
  have hh := (abs_le.mp (expansion he o hs.sparse hφ le_rfl hr hr')).2
  rw [kill_ev (hs.D o),kill_ev (hs.diff o G),Complex.zero_re] at hh
  linarith only [hh]

theorem turned_lower (hs : Sparse ψ p) (hn : mass ψ = 1) (hf : Half o ψ) (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hr' : r ≤ 1/64) :
    (ev ψ D).re / 2 - r^2 * (2 * (ev ψ (sum G (effective o G))).re) ≤
      turned G o ψ r + 34816*XY.volume L*p*r^2 + 2*quartic L*r^4 := by
  have hh := (abs_le.mp (expansion he o hs hn hp hr hr')).1
  have hw := (Complex.re_le_norm _).trans (rest_total he o hn hf)
  have hg := (abs_le.mp (hs.gain he o hn hp)).2
  change _ ≤ 2048*XY.volume L*p at hg
  linarith only [hh,mul_le_mul_of_nonneg_left hw hr,mul_le_mul_of_nonneg_right hr' (D_nonneg o ψ),
    mul_le_mul_of_nonneg_left hg (sq_nonneg r)]

end Exchange
end Hubbard.Electron

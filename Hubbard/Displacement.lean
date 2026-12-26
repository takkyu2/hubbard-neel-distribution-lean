module

public import Hubbard.Sequence
public import Hubbard.Relative

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

open scoped ComplexOrder MatrixOrder InnerProductSpace
open Reflection NormedSpace
namespace Record

namespace Signal
open Support Exchange Flip Pieces
variable {S J : Type} [CommGroup S] (F : J → Bank S) {L : ℕ} (he : Even (L+3))
    (Y : Finset (Site L)) (d m : ℕ)

open Circuit
variable [Fintype S]

abbrev sources (F : J → Bank S) : J → (S → Operator X) →L[ℂ] (S → Operator X) :=
  fun i => Bank.op (Operator X) (F i)

def fixed (S : Type) (A : Operator X) : S → Operator X := fun _ => A

theorem fixed_cost (A : Operator X) : Cost (sources F) d (fixed S A) ‖A‖ := by
  apply (Cost.const (A:=fixed S A)
    (fun i => signal_leaves _ _ (fun _ _ => rfl)) (fun _ _ => rfl)).mono
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun _ => le_rfl

theorem fixed_exp_cost {A : Operator X} (h : Aᴴ = -A) (t : ℝ) :
    Cost (sources F) d (Motion.U (fixed S A) t) 1 := by
  have he : Motion.U (fixed S A) t = fixed S (Motion.U A t) := by
    funext s
    rw [U_point]
    rfl
  rw [he]
  apply (fixed_cost F d _).mono
  let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
  have hh : (t:ℂ) • A ∈ skewAdjoint (Operator X) := by
    rw [skewAdjoint.mem_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,h,smul_neg]
  exact (CStarRing.norm_coe_unitary ⟨_,exp_mem_unitary_of_mem_skewAdjoint hh⟩).le

theorem pin_self (p : X × Bool) : (cp (pin p.1 p.2))ᴴ = cp (pin p.1 p.2) := by
  have hc (V : Op X) : (cp V)ᴴ = cp Vᴴ := by
    ext i j : 1
    simp [cp,Matrix.conjTranspose_apply]
  rw [hc,pin_adj]

theorem pin_bound (G : Lattice X) (p : X × Bool) :
    ‖cp (pin p.1 p.2)‖ ≤ 2 := by
  rw [← gate_eq (shiba_gate G (spinOrder X)),pin_single]
  exact single_bound ..

def device (a : Field X) : Operator X := ∑ p, a p • cp (pin p.1 p.2)

theorem device_sub (a b : Field X) : device (a-b) = device a-device b := by
  simp only [device,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem device_skew (a : Field X) (h : ∀ p, conj (a p) = -a p) :
    (device a)ᴴ = -device a := by
  simp only [device,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,h,
    pin_self,neg_smul,Finset.sum_neg_distrib]

def weight (a : Field X) := ∑ p, ‖a p‖

theorem weight_nonneg (a : Field X) : 0 ≤ weight a := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem device_norm (G : Lattice X) (a : Field X) : ‖device a‖ ≤ 2 * weight a := by
  rw [device,weight,Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (pin_bound G p) (norm_nonneg _)

theorem tilt_shift (G : Lattice X) (t u e : ℝ) (a b : Field X) :
    tilt G t u e a = tilt G t u e b + device (fun p => ((u:ℂ)/2)*(a p-b p)) := by
  simp only [tilt,addField,device,Finset.smul_sum,add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  module


variable {F he Y d} {W : Steps (S → Operator (Site L))} {t u e : ℝ}

def Local (Y : Finset X) (a : Field X) := ∀ p, p.1 ∉ Y → a p = 0

def atPin (S : Type) (p : X × Bool) := fixed S (cp (pin p.1 p.2))

omit [Fintype S] in
theorem layer_pin {p : Site L × Bool} (hi : p.1 ∈ Y) :
    Layer F he Y d 1 0 (atPin S p) := by
  refine Layer.start (V:=cp (pin p.1 p.2)) (T:={p.1}) ?_ (by simp) (Finset.singleton_subset_iff.mpr hi)
  rw [pin_single]
  exact single_site (spinOrder _) (Finset.mem_singleton_self _) p.2

omit [CommGroup S] in
theorem pin_norm (G : Lattice X) (p : X × Bool) :
    ‖atPin S p‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
      (fun _ => pin_bound G p)

theorem valid.pin_change {p : Site L × Bool} (h : valid F he Y d t u e W)
    (hi : p.1 ∈ Y) (hz : clock W * speed t u 1 ≤ 1/2) :
    Cost (sources F) d (push W (atPin S p)-atPin S p) (4 * (clock W * speed t u 1)) := by
  apply (h.difference (layer_pin (he:=he) (F:=F) (d:=d) hi) hz).mono
  have hh : 0 ≤ clock W * speed t u 1 := by
    rw [← span_actions]
    exact mul_nonneg (spanTime_nonneg _) (speed_nonneg ..)
  apply mul_le_mul_of_nonneg_right _ hh
  linarith only [pin_norm (S:=S) (squareBox he) p]


omit [CommGroup S] [Fintype S] in
theorem split_device (a : Field X) :
    fixed S (device a) = ∑ p, a p • atPin S p := by
  funext s
  rw [Finset.sum_apply]
  rfl

theorem valid.device_change {a : Field (Site L)} (h : valid F he Y d t u e W)
    (hl : Local Y a) (hz : clock W * speed t u 1 ≤ 1/2) :
    Cost (sources (X:=Site L) F) d (push W (fixed S (device a)) - fixed S (device a))
      (4 * weight a * (clock W * speed t u 1)) := by
  have hp (p : Site L × Bool) :
      Cost (sources (X:=Site L) F) d (a p • (push W (atPin S p)-atPin S p))
        (4 * ‖a p‖ * (clock W * speed t u 1)) := by
    by_cases hi : p.1 ∈ Y
    · exact ((h.pin_change (p:=p) hi hz).smul (a p)).mono (le_of_eq (by ring))
    rw [hl p hi,zero_smul,norm_zero,mul_zero,zero_mul]
    intro φ b _ _
    simp
  rw [split_device,push,map_sum,← Finset.sum_sub_distrib,weight,Finset.mul_sum,Finset.sum_mul]
  simp only [map_smul,← smul_sub]
  exact Cost.sum (P:=sources (X:=Site L) F) Finset.univ (fun p _ => hp p)


theorem valid.device_cost {a v : Field (Site L)} {R : ℝ}
    (h : valid F he Y d t u e W)
    (hl : Local Y a) (hT : clock W ≤ R) (hz : R * speed t u 1 ≤ 1/2) :
    Cost (sources (X:=Site L) F) d (push W (fixed S (device a)) - fixed S (device v))
      (4 * weight a * (R * speed t u 1) + 2 * weight (a-v)) := by
  have hh := mul_le_mul_of_nonneg_right hT (speed_nonneg 1 t u)
  have hc := h.device_change hl (hh.trans hz)
  have hm := (fixed_cost (S:=S) F d (device (a-v))).mono (device_norm (squareBox he) _)
  rw [device_sub,show fixed S (device a-device v) =
      fixed S (device a) - fixed S (device v) by rfl] at hm
  have hp := hc.add hm
  rw [sub_add_sub_cancel] at hp
  exact hp.mono (add_le_add (mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by norm_num) (weight_nonneg _))) le_rfl)



def fee (t u R : ℝ) (a v : Field X) :=
  2 * (4 * weight a * (R * speed t u 1) + 2 * weight (a-v))

theorem fee_nonneg (t u : ℝ) {R : ℝ} (hr : 0 ≤ R) (a v : Field X) :
    0 ≤ fee t u R a v := by
  have h1 := weight_nonneg a
  have h2 := weight_nonneg (a-v)
  have := speed_nonneg 1 t u
  unfold fee
  positivity

variable [Fintype J]

theorem valid.ratio_cost {a v : Field (Site L)} {R T : ℝ} {b : S → Field (Site L)}
    (h : valid F he Y d t u e W) (hb : Signal.Admissible F Y d b)
    (hl : Local Y a) (hv : ∀ p, conj (v p) = -v p)
    (hT : 0 ≤ T) (hR : clock W + T ≤ R) (hz : R * speed t u 1 ≤ 1/2) :
    Cost (sources (X:=Site L) F) d (push W (Motion.U (base t u e he b + fixed S (device a)) T *
        Motion.U (base t u e he b) (-(T:ℂ))))
      (Real.exp (fee t u R a v*T)) := by
  have hh : 0 ≤ clock W := by rw [← span_actions]; exact spanTime_nonneg _
  have hr := (add_nonneg hh hT).trans hR
  refine rel_cost W _ _ (fixed S (device v)) (fixed_exp_cost F d (device_skew v hv))
    ?_ ?_ hT
  · intro s hs
    let D := [((T:ℂ)-s,base t u e he b)]
    have hd : valid F he Y d t u e D := by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨b,hb,rfl⟩
    apply (h.append hd).device_cost hl _ hz
    have heq : clock D = T-s := by
      simp only [D,Circuit.clock,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [clock_append,heq]
    linarith [hs.1]
  have h1 := weight_nonneg a
  have h2 := weight_nonneg (a-v)
  have h3 := speed_nonneg 1 t u
  positivity

end Signal
end Record
end Hubbard.Electron

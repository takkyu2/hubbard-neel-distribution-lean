module

public import Hubbard.FanMode

@[expose] public section
noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion Exchange
namespace Charge

variable {X : Type} [Fintype X] (o : Ordering X)

variable {A B : Operator X} {j k : X}

open scoped ComplexOrder

def heat (K : Operator X) (t : ℝ) := Flow.U (-K) t

theorem heat_adj {K : Operator X} (h : K.PosSemidef) (t : ℝ) :
    (heat K t)ᴴ = heat K t := by
  rw [heat,Flow.U,← Matrix.star_eq_conjTranspose,NormedSpace.star_exp,star_smul,
      star_trivial,star_neg,Matrix.star_eq_conjTranspose,h.isHermitian.eq]

def surround (G : Operator X) (s t : ℝ) : Operator X →L[ℝ] Operator X :=
  ContinuousLinearMap.mulLeftRight ℝ _ (heat G s) (heat G t)


theorem missing (j k : X) : failure j k = bad j + good j * bad k := by
  rw [failure,active,good,good,mul_sub,mul_one];abel

theorem missing_adj (j k : X) : (failure j k)ᴴ = failure j k := by simp [failure,active_adj]

theorem missing_estimate {p : ℝ} {G : Operator X}
    (hj : ‖bad j * G‖ ≤ p) (hk : ‖bad k * G‖ ≤ p) :
    ‖failure j k * G‖ ≤ 2*p := by
  rw [missing,add_mul,mul_assoc,two_mul]
  exact (norm_add_le ..).trans (add_le_add hj ((norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Bound.proj (good_adj _) (good_sq _))).trans hk)))

theorem reverse_cost {p : ℝ} {G Z : Operator X} (hG : Gᴴ = G) (hZ : ‖Z * G‖ ≤ p) :
    ‖G * Zᴴ‖ ≤ p := by
  rwa [← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_mul,hG] at hZ

structure Suppressed (o : Ordering X) (j k : X) (a p c : ℝ) (G : Operator X) : Prop where
  self : Gᴴ = G
  unit : ‖G‖ ≤ 1
  active : ‖failure j k * G‖ ≤ 2*p
  defect : ‖pairR o a j k * G‖ ≤ c

theorem response_bound {a p c : ℝ} {S V : Operator X}
    (hs : Suppressed o j k a p c S) (ht : Suppressed o j k a p c V) (h : Aligned B) (hd : j ≠ k) :
    ‖S * (bracket (Exchange.transfer o j k) B - a • bracket (unperturbed o j k) B) * V‖ ≤
      (16*c + 32*p^2) * ‖B‖ := by
  have hf := reverse_cost hs.self hs.active
  rw [missing_adj] at hf
  have hb := Bound.comm (make_norm o j k) (le_refl ‖B‖)
  have ha := Bound.comm (adj_norm o j k) (le_refl ‖B‖)
  have ht' := Bound.comm (transfer_norm o j k) (le_refl ‖B‖)
  rw [bond_reduction o h hd a,mul_add,mul_add,add_mul,add_mul]
  have hx := (Bound.add (Bound.add
    (Bound.mul (Bound.mul (reverse_cost hs.self hs.defect) hb) ht.unit)
    (Bound.mul hs.unit (Bound.mul ha ht.defect)))
    (Bound.mul (Bound.mul hf ht') ht.active))
  apply le_trans _ (show c*(2*4*‖B‖)*1 + 1*(2*4*‖B‖*c) +
    2*p*(2*4*‖B‖)*(2*p) = (16*c + 32*p^2) * ‖B‖ from by ring).le
  simpa only [mul_assoc] using hx

theorem later {G : Operator X} (h : G.PosSemidef) {T s : ℝ} (ht : T ≤ s) (Z : Operator X) :
    ‖Z * heat G s‖ ≤ ‖Z * heat G T‖ := by
  let +nondep : NormedAlgebra ℚ (Op (Mode X)) := .restrictScalars ℚ ℝ _
  have hh : heat G s = heat G T * heat G (s-T) := by
    rw [heat,heat,heat,Flow.U,Flow.U,Flow.U,
      ← NormedSpace.exp_add_of_commute (((Commute.refl (-G)).smul_left T).smul_right (s-T)),
      ← add_smul,add_sub_cancel]
  rw [hh,← mul_assoc]
  exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _)
    (contraction_time h (sub_nonneg.mpr ht)))

end Charge
end Hubbard.Electron

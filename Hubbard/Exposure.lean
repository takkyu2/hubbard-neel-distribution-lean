module

public import Hubbard.Quiet

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace
namespace Hubbard.Circuit
open Motion

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

theorem split_ratio (W V R : Steps B) (A D : B) (z : ℂ) :
    push W (process ((z,D)::V) * rewind ((z,A)::R)) =
      push W (U D z * U A (-z)) * push (W++[(z,A)]) (process V * rewind R) := by
  rw [push_append,← push_mul,process_cons,rewind_cons,push_eq [(z,A)]]
  have he : process [(z,A)] = U A z := by simp [process]
  have hr : rewind [(z,A)] = U A (-z) := by simp [rewind]
  rw [he,hr]
  simp only [← mul_assoc]
  rw [mul_assoc (U D z) (U A (-z)),U_cancel,mul_one]

end Hubbard.Circuit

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
variable [Fintype S] (t u e : ℝ)

def exposure (t u R : ℝ) (k : S) (w : List (Frame X S)) := (w.map fun f =>
  fee t u R (shiftBy u f.2 k) (imag (shiftBy u f.2 k)) * f.1.val).sum

def ratio (k : S) (w : List (Frame (Site L) S)) :=
  process (w.map (shifted he Y d t u e k)) * rewind (w.map (normal he Y d t u e))

variable {F he Y d t u e} {w : List (Frame (Site L) S)} {k s : S} {R : ℝ}

theorem ratio_eq (hs : quiet Y d w s) (hk : inside Y w k) :
    ratio he Y d t u e k w s * run (squareBox he) t u e w s =
      run (squareBox he) t u e w (k*s) := by
  rw [← normal_eq (he:=he) hs,← shifted_eq (he:=he) hs hk]
  unfold ratio
  rw [← Pi.mul_apply,mul_assoc,rewind_process,mul_one]

variable [Fintype J]
theorem cost_aux (hw : spread F w) (hk : inside Y w k)
    (hR : R * speed t u 1 ≤ 1/2) {W : Steps (S → Operator (Site L))}
    (hW : valid F he Y d t u e W) (hT : clock W + length w ≤ R) :
    Cost (sources (X:=Site L) F) d (push W (ratio he Y d t u e k w))
      (Real.exp (exposure t u R k w)) := by
  induction w generalizing W with
  | nil =>
    have h1 : ratio he Y d t u e k ([] : List (Frame (Site L) S)) = 1 := by
      simp [ratio,process,rewind]
    rw [h1,push_eq,mul_one,process_rewind,show exposure t u R k
        ([] : List (Frame (Site L) S)) = 0 by simp [exposure],Real.exp_zero]
    exact Cost.one
  | cons f w ih =>
    let z : ℂ := f.1.val
    let B := base t u e he (clear Y d f.2)
    let a := shiftBy u f.2 k
    let D := fixed S (device a)
    have hf : f ∈ f::w := List.mem_cons_self ..
    have hb : Signal.Admissible F Y d (clear Y d f.2) := hw.admissible hf
    have hw' : spread F w := fun g hg => hw g (List.mem_cons_of_mem _ hg)
    have hk' : inside Y w k := fun g hg => hk g (List.mem_cons_of_mem _ hg)
    have ha : length (f::w) = f.1.val+length w := by simp [length]
    rw [ha,← add_assoc] at hT
    have hx := (le_add_of_nonneg_right (length_nonneg w)).trans hT
    have hm := hW.ratio_cost (v:=imag a) hb (hk.locality u hf) (imag_skew a) f.1.2 hx hR
    have hB : valid F he Y d t u e [(z,B)] := by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨_,hb,rfl⟩
    have hn : clock (W++[(z,B)]) + length w ≤ R := by
      have h1 : clock [(z,B)] = f.1.val := by
        simp [Circuit.clock,z,abs_of_nonneg f.1.2]
      rwa [clock_append,h1]
    have hg := ih hw' hk' (hW.append hB) hn
    have hh : exposure t u R k (f::w) = fee t u R a (imag a)*f.1.val +
        exposure t u R k w := by simp only [exposure,List.map_cons,List.sum_cons,a]
    rw [hh,Real.exp_add]
    change Cost _ _ (push W (process ((z,B+D)::w.map (shifted he Y d t u e k)) *
      rewind ((z,B)::w.map (normal he Y d t u e)))) _
    rw [split_ratio]
    exact hm.mul hg (Real.exp_pos _).le


theorem ratio_bound (hw : spread F w) (hk : inside Y w k)
    (hR : R * speed t u 1 ≤ 1/2) (hT : length w ≤ R) :
    Cost (sources (X:=Site L) F) d (ratio he Y d t u e k w)
      (Real.exp (exposure t u R k w)) := by
  have hh : valid F he Y d t u e [] := by simp [valid]
  have ht := cost_aux hw hk hR hh (by simpa [Circuit.clock] using hT)
  have heq (A : S → Operator (Site L)) : push [] A = A := by simp [push,evalAt,actions]
  rwa [heq] at ht

end Signal
end Record
end Hubbard.Electron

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
variable {S : Type} [CommGroup S]

theorem weight_imag_eq (a : Field X) :
    weight (a-imag a) = ∑ p, |(a p).re| := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : a p - imag a p = ((a p).re:ℂ) := by
    rw [sub_eq_iff_eq_add,imag,Complex.re_add_im]
  rw [Pi.sub_apply,h,Complex.norm_real,Real.norm_eq_abs]

omit [Fintype X] in
theorem delta_norm (u : ℝ) (v : Marking X S) (k : S) (p : X × Bool) :
    ‖shiftBy u v k p‖ = |u|/2 * ‖(v p).val k - 1‖ := by
  rw [shiftBy,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]

theorem gap_re (z : ℂ) (hz : ‖z‖ = 1) : |z.re-1| = ‖z-1‖^2/2 := by
  have hr : z.re ≤ 1 := (Complex.re_le_norm _).trans_eq hz
  rw [abs_of_nonpos (sub_nonpos.mpr hr),← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  simp [Complex.normSq_eq_norm_sq,hz]
  ring

omit [Fintype X] in
theorem delta_re (u : ℝ) (v : Marking X S) (k : S) (p : X × Bool) :
    |(shiftBy u v k p).re| = |u|/4 * ‖(v p).val k - 1‖^2 := by
  have he : ((u:ℂ)/2) = ((u/2:ℝ):ℂ) := by simp
  rw [shiftBy,he,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re,abs_mul,
    gap_re _ ((v p).unit k),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring


theorem fee_eq (t u R : ℝ) (v : Marking X S) (k : S) :
    fee t u R (shiftBy u v k) (imag (shiftBy u v k)) =
      |u| * ∑ p, (4 * R * speed t u 1 * ‖(v p).val k - 1‖ + ‖(v p).val k - 1‖^2) := by
  rw [fee,weight_imag_eq]
  simp only [weight,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [delta_re,delta_norm]
  ring

theorem fee_inv (t u R : ℝ) (v : Marking X S) (k : S) :
    fee t u R (shiftBy u v k⁻¹) (imag (shiftBy u v k⁻¹)) =
      fee t u R (shiftBy u v k) (imag (shiftBy u v k)) := by
  rw [fee_eq,fee_eq]
  have he (p) : ‖(v p).val k⁻¹-1‖ = ‖(v p).val k-1‖ := by
    rw [Tone.inv,← map_one (starRingEnd ℂ),← map_sub,RCLike.norm_conj,map_one]
  simp only [he]

theorem exposure_inv (t u R : ℝ) (k : S) (w : List (Frame X S)) :
    exposure t u R k⁻¹ w = exposure t u R k w := by
  simp only [exposure,fee_inv]

end Signal
end Record
end Hubbard.Electron

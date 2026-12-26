module

public import Hubbard.Mobile
public import Hubbard.TransportDisk

@[expose] public section
noncomputable section
open Classical Filter Topology NormedSpace
namespace Hubbard.Circuit
open Motion

variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem scale_step (W : Steps B) (X V : B) (z w : ℂ) :
    push (W++[(z,w • X)]) V = push (W++[(z*w,X)]) V := by
  have hh : Motion.adjoint (w • X) = w • Motion.adjoint X := by
    apply ContinuousLinearMap.ext
    intro Y
    rw [smul_apply,ad_apply,ad_apply,smul_mul_assoc,mul_smul_comm,smul_sub]
  simp only [push,evalAt,actions,List.map_append,List.map_cons,List.map_nil,
    List.prod_append,List.prod_cons,List.prod_nil,mul_one,U,hh,smul_smul]

omit [CompleteSpace B] in
theorem scale_step_alt (X : B) (z w : ℂ) :
    U (w • X) z = U X (z*w) := by rw [U,U,smul_smul]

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

variable {t u e he Y d F} {V Z : Operator (Site L)} {R B C : ℝ}

open Motion
variable [Fintype J]

def pulse (A : Operator X) (z : ℂ) (a : Field X) :=
  exp (z • A + device a) * U A (-z)

theorem pulse_zero (A : Operator X) (a : Field X) : pulse A 0 a = exp (device a) := by
  rw [pulse,zero_smul,zero_add,neg_zero,U_zero,mul_one]

omit [CommGroup S] in
theorem pulse_fixed (A : Operator X) (z : ℂ) (a : Field X) :
    fixed S (pulse A z a) =
      U (z • fixed S A + fixed S (device a)) (↑(1:ℝ)) *
        U (z • fixed S A) (-(↑(1:ℝ))) := by
  funext s
  rw [Pi.mul_apply,U_point,U_point,Pi.add_apply,Pi.smul_apply]
  change pulse A z a = U (z • A + device a) _ * U (z • A) _
  rw [scale_step_alt,Complex.ofReal_one,neg_mul,one_mul,U,one_smul,pulse]

omit [Fintype S] [Fintype J] in
theorem valid.neutral (z : ℂ) :
    valid F he Y d t u e [(z,fixed S (-generator (squareBox he) t u e))] := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  refine ⟨fun _ => 1,⟨fun _ _ => norm_one,fun _ => ?_,fun _ _ _ _ _ => rfl⟩,?_⟩
  · exact ⟨∅,by simp,fun _ _ _ _ => rfl⟩
  funext i
  simp [base,fixed,tilt_one]


variable {a v : Field (Site L)} {z : ℂ} {T : ℝ}
theorem Mobile.pulse (he : Even (L+3)) (e : ℝ)
    (hl : Local Y a) (hv : ∀ p, conj (v p) = -v p)
    (ht : R + ‖z‖ ≤ T) (hR : T * speed t u 1 ≤ 1/2) :
    Mobile F he Y d t u e R (Real.exp (fee t u T a v))
      (Signal.pulse (-generator (squareBox he) t u e) z a) := by
  intro W hw hw'
  have h0 : 0 ≤ clock W := by rw [← span_actions]; exact spanTime_nonneg _
  have hT := (add_nonneg (h0.trans hw') (norm_nonneg _)).trans ht
  let A := fixed S (-generator (squareBox he) t u e)
  rw [pulse_fixed,← mul_one (fee t u T a v)]
  refine rel_cost W (z • A) _ (fixed S (device v)) (fixed_exp_cost F d (device_skew v hv))
    ?_ ?_ zero_le_one
  · intro s hs
    rw [scale_step]
    have hx : clock (W++[((↑(1:ℝ) - (s:ℂ))*z,A)]) ≤ T := by
      have hy : ‖(↑(1:ℝ) - (s:ℂ))*z‖ ≤ ‖z‖ := by
        rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1)
      rw [clock_append,show clock [((↑(1:ℝ) - (s:ℂ))*z,A)] = ‖(↑(1:ℝ) - (s:ℂ))*z‖ by
        simp [Circuit.clock]]
      exact (add_le_add hw' hy).trans ht
    exact (hw.append (valid.neutral _)).device_cost hl hx hR
  have h1 := weight_nonneg a
  have h2 := weight_nonneg (a-v)
  have h3 := speed_nonneg 1 t u
  positivity

theorem Mobile.exp (he : Even (L+3)) (e : ℝ)
    (hl : Local Y a) (hv : ∀ p, conj (v p) = -v p)
    (hR : R * speed t u 1 ≤ 1/2) :
    Mobile F he Y d t u e R (Real.exp (fee t u R a v)) (NormedSpace.exp (device a)) := by
  have hh := Mobile.pulse (F:=F) (d:=d) (R:=R) (z:=0) he e hl hv (by simp) hR
  rwa [pulse_zero] at hh

omit [Fintype J] in
theorem Mobile.shift (h : Mobile F he Y d t u e R B V) {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖U (-generator (squareBox he) t u e) w * V * U (-generator (squareBox he) t u e) (-w)‖ ≤ B := by
  have hh := (h _ (valid.neutral w) (by simpa [Circuit.clock])).bound 1
  rw [push_eq] at hh
  simpa only [process,rewind,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.prod_cons,List.prod_nil,mul_one,Pi.mul_apply,U_point,fixed] using hh


theorem pulse_bound {s : ℂ} (he : Even (L+3)) (e : ℝ)
    (hv : ∀ p, conj (v p) = -v p)
    (ht : ‖s‖ + ‖z‖ ≤ T) (hR : T * speed t u 1 ≤ 1/2) :
    ‖transport (-generator (squareBox he) t u e) s
      (pulse (-generator (squareBox he) t u e) z a)‖ ≤ Real.exp (fee t u T a v) := by
  have hl : Local Finset.univ a := by simp [Local]
  exact (Mobile.pulse (F:=(Empty.elim : Empty → Bank Unit)) (d:=0) he e hl hv ht hR).shift le_rfl

theorem pulse_diff (A : Operator X) (s : ℂ) {g : ℂ → ℂ} {b : ℂ → Field X}
    (hg : Differentiable ℂ g) (hb : ∀ p, Differentiable ℂ (fun w => b w p)) :
    Differentiable ℂ (fun w => transport A s (pulse A (g w) (b w))) := by
  have he : Differentiable ℂ (exp : Operator X → Operator X) :=
    fun x => (exp_analytic (𝕂:=ℂ) x).differentiableAt
  have hd : Differentiable ℂ (fun w => device (b w)) := by
    apply Differentiable.fun_sum
    exact fun p _ => (hb p).smul (differentiable_const _)
  have h1 := he.comp ((hg.smul (differentiable_const A)).add hd)
  have h2 := he.comp (hg.neg.smul (differentiable_const A))
  exact ((differentiable_const (U A s)).mul (h1.mul h2)).mul (differentiable_const (U A (-s)))

theorem pulse_disk {s : ℂ} (he : Even (L+3)) (e : ℝ)
    {g : ℂ → ℂ} {b : ℂ → Field (Site L)}
    (hg : Differentiable ℂ g) (hb : ∀ p, Differentiable ℂ (fun w => b w p))
    (hR : T * speed t u 1 ≤ 1/2)
    (h : ∀ w : ℂ, ‖w‖ < R → ‖s‖ + ‖g w‖ ≤ T ∧
      ∃ v : Field (Site L), (∀ p, conj (v p) = -v p) ∧ fee t u T (b w) v ≤ B) :
    Mesh.Disk (fun w => transport (-generator (squareBox he) t u e) s
      (pulse (-generator (squareBox he) t u e) (g w) (b w))) R (Real.exp B) := by
  refine ⟨pulse_diff _ _ hg hb,fun w hw => ?_⟩
  obtain ⟨ht,v,hv,hc⟩ := h w hw
  exact (pulse_bound he e hv ht hR).trans (Real.exp_le_exp.mpr hc)

end Signal
end Record
end Hubbard.Electron

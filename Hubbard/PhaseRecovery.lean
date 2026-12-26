module

public import Hubbard.BundlePhase
public import Hubbard.Recovery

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
open Pieces Motion Sampling Script TimedInput
variable {L m n : ℕ} {he : Even (L+3)}
    {t u e T τ R ε η B E' : ℝ} {a : Field (Site L)} {Y : Finset (Site L)}
    {K : Kit m n τ} {F : Test (Site L) m} {P Q : Operator (Site L)}

def reflected (a : Field X) : Field X := fun p => conj (a p)

theorem reflected_weight (a : Field X) : weight (reflected a) = weight a := by
  simp [weight,reflected]

theorem Stable.bound {s : ℂ} (h : Stable he Y t u e T B P) (hs : ‖s‖ ≤ T) :
    ‖transport (-generator (squareBox he) t u e) s P‖ ≤ B :=
  (h (Empty.elim : Empty → Bank Unit) 0).shift hs

theorem Stable.diagonal (he : Even (L+3)) (e : ℝ) (h : Scale t u T R τ ε η n)
    (ht : 0 ≤ T) (hl : Local Y a) (ha : Slim a (η*ε*(τ*u/2))) :
    Stable he Y t u e T (Real.exp (budget t u T η a)) (exp (device a)) := by
  intro S J _ _ _ G d
  exact (Mobile.exp he e hl (imag_skew a) h.hR).mono (Real.exp_le_exp.mpr (h.control ht ha))

theorem Stable.reflected (he : Even (L+3)) (e : ℝ) (h : Scale t u T R τ ε η n)
    (ht : 0 ≤ T) (hl : Local Y a) (ha : Slim a (η*ε*(τ*u/2))) :
    Stable he Y t u e T (Real.exp (budget t u T η a)) (cc (exp (device a))) := by
  have hx : cc (device a) = device (Signal.reflected a) := by
    simp [device,cc_smul,cc_cp,cc_pin,Signal.reflected]
  have hl' : Local Y (Signal.reflected a) := fun p hp => by simp [Signal.reflected,hl p hp]
  have ha' : Slim (Signal.reflected a) (η*ε*(τ*u/2)) :=
    ⟨fun p => by simpa [Signal.reflected] using ha.size p,
     fun p => by simpa [Signal.reflected] using ha.real p⟩
  have hh : budget t u T η (Signal.reflected a) = budget t u T η a := by
    rw [budget,budget,reflected_weight]
  rw [cc_exp,hx,← hh]
  intro S J _ _ _ G d
  exact Stable.diagonal he e h ht hl' ha' G d



theorem merge_error {B : Type} [NormedRing B] {P Q V W : B} {b c r s : ℝ}
    (hp : ‖P‖ ≤ b) (hq : ‖P-Q‖ ≤ c) (hv : ‖V‖ ≤ r) (hw : ‖V-W‖ ≤ s) :
    ‖P*V-Q*W‖ ≤ c*r + (b+c)*s := by
  have hc := (norm_nonneg _).trans hq
  have hk : ‖Q‖ ≤ b+c := by
    simpa only [sub_sub_cancel] using (norm_sub_le P (P-Q)).trans (add_le_add hp hq)
  rw [show P*V-Q*W = (P-Q)*V+Q*(V-W) by noncomm_ring]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans (mul_le_mul hq hv (norm_nonneg _) hc))
    ((norm_mul_le ..).trans (mul_le_mul hk hw (norm_nonneg _) ((norm_nonneg _).trans hk))))

theorem transport_product (A : Operator X) (s : ℂ) (P V : Operator X) :
    transport A s (P*V) = transport A s P * transport A s V := by
  simp only [transport,← mul_assoc]
  rw [mul_assoc (U A s * P) (U A (-s)),U_cancel,mul_one]

theorem transport_diff (A : Operator X) (s : ℂ) (P V : Operator X) :
    transport A s (P-V) = transport A s P - transport A s V := by
  simp only [transport,mul_sub,sub_mul]

theorem Scale.residual (he : Even (L+3)) (e : ℝ)
    (hs : Scale t u T R τ ε η n)
    (ht : 4*τ+2*R ≤ T) (hl : Local Y a) (ha : Slim a (η*ε*(τ*u/2)))
    (hp : Stable he Y t u e T B P)
    (ho : F.output (squareBox he) t u e K.h.val =
      Test.frame (-generator (squareBox he) t u e) (m*K.h.val/2) Q)
    (hq : ‖transport (-generator (squareBox he) t u e) ((4*τ:ℝ):ℂ) (P-Q)‖ ≤ E') :
    ‖Signal.residual (squareBox he) t u e K.script (bundle u τ ε n F a) (P*exp (device a))‖ ≤
      E' * Real.exp (budget t u T η a) +
        (B+E') * resolution n (budget t u T η a) τ R ε := by
  let s := ((4*τ:ℝ):ℂ)
  have hw : ‖s‖ = 4*τ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) hs.hp)]
  have hw' : ‖s‖ ≤ T := by linarith only [hw,ht,hs.ha,hs.hp]
  have hT := (norm_nonneg _).trans hw'
  have heq : K.script.duration / 2 = 4*τ := by rw [K.time]; ring
  rw [Signal.residual,batch_output _ ho,heq,transport_product]
  rw [transport_diff] at hq
  exact merge_error (Stable.bound hp hw') hq
    (Stable.bound (Stable.diagonal he e hs hT hl ha) hw')
    (hs.approximation he e (by rw [hw]; exact ht) ha)



def allowance (B r H V : ℝ) := B*Real.exp H + (V + 2*V*Real.exp r)

theorem Scale.recover (he : Even (L+3)) (e : ℝ)
    (hs : Scale t u T R τ ε η n)
    (ht : 4*τ+2*R ≤ T) (hl : Local Y a) (ha : Slim a (η*ε*(τ*u/2)))
    (hb : 0 ≤ B) (hp : Stable he Y t u e T B P) (hr : cc P = P)
    (hf : F.Local Y)
    (ho : F.output (squareBox he) t u e K.h.val =
      Test.frame (-generator (squareBox he) t u e) (m*K.h.val/2) Q)
    (hq : ‖transport (-generator (squareBox he) t u e) ((4*τ:ℝ):ℂ) (P-Q)‖ ≤ E') :
    Recovers he Y t u e T K.script (P*exp (device a))
      (allowance B (tariff t u T η a Y m K.h.val) (budget t u T η a) (massBound F n))
      (E' * Real.exp (budget t u T η a) +
        (B+E') * resolution n (budget t u T η a) τ R ε) := by
  have hT : 0 ≤ T := by linarith only [ht,hs.ha,hs.hp]
  have hv : 0 ≤ massBound F n := by
    have h : 0 ≤ F.variation := Finset.sum_nonneg fun _ _ => abs_nonneg _
    unfold massBound
    positivity
  refine ⟨bundle u τ ε n F a,batch_local hf hl,batch_unitary hf,?_,?_,?_,?_,
    hs.residual he e ht hl ha hp ho hq⟩
  · refine batch_mass.trans ?_
    unfold allowance
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  · refine Stable.mono (Stable.mul hp (Stable.diagonal he e hs hT hl ha) hb) ?_
    exact le_add_of_nonneg_right (by positivity)
  · rw [map_mul,hr]
    refine Stable.mono (Stable.mul hp (Stable.reflected he e hs hT hl ha) hb) ?_
    exact le_add_of_nonneg_right (by positivity)
  exact (batch_cost hf hs hT ha).trans ((le_add_of_nonneg_left hv).trans
    (le_add_of_nonneg_left (by positivity)))

end Signal
end Record
end Hubbard.Electron

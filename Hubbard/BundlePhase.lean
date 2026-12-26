module

public import Hubbard.Arcs
public import Hubbard.Insertion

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
open Pieces Script Motion Sampling TimedInput
variable {t u e T τ R ε η : ℝ} {n m : ℕ}
    {a : Field X} {Y : Finset X}

def angleField (D ε v : ℝ) (a : Field X) : Field X :=
  fun p => Arc.wheel ε (a p/D) v

omit [Fintype X] in
theorem wave_pure (D ε v : ℝ) (a : Field X) (p : X × Bool) :
    ‖angleField D ε v a p‖ = 1 := Arc.wheel_real _ _ _

omit [Fintype X] in
theorem wave_bound {D ε v : ℝ} (h : Local Y a) (p : X × Bool) (hp : p.1 ∉ Y) :
    angleField D ε v a p = 1 := by simp [angleField,h p hp,Arc.wheel_zero]

omit [Fintype X] in
theorem turn_eq (u z ε v : ℝ) (a : Field X) :
    turn (z*u/2) ε a v = z • Script.change u (angleField (z*u/2) ε v a) := by
  funext p
  simp only [turn,Arc.source,Pi.smul_apply,← Complex.coe_smul,smul_eq_mul,Script.change,angleField,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem device_real (z : ℝ) (a : Field X) :
    device (z • a) = z • device a := by
  simp only [device,Finset.smul_sum,Pi.smul_apply,smul_assoc]

theorem pulse_eq (G : Lattice X) (t u e z ε v : ℝ) (a : Field X) :
    let A := -generator G t u e
    pulse A z (turn (z*u/2) ε a v) =
      Flow.U (tilt G t u e (angleField (z*u/2) ε v a)) z * U A (-(z:ℂ)) := by
  let f := angleField (z*u/2) ε v a
  have h1 : tilt G t u e f = -generator G t u e + device (Script.change u f) := by
    rw [tilt_shift G t u e f 1,tilt_one]
    rfl
  dsimp only
  rw [pulse,show tilt G t u e (angleField (z*u/2) ε v a) = _ from h1,turn_eq,device_real,Flow.U,smul_add,Complex.coe_smul]

theorem scaled_fee {z : ℝ} (hz : 0 ≤ z) (a : Field X) :
    fee t u T (z • a) (imag (z • a)) = fee t u T a (imag a)*z := by
  have hw : weight (z • a) = z*weight a := by
    simp [weight,Pi.smul_apply,abs_of_nonneg hz,Finset.mul_sum]
  have hl : weight (z • a - imag (z • a)) = z * weight (a - imag a) := by
    simp only [weight_imag_eq,Pi.smul_apply,← Complex.coe_smul,smul_eq_mul,
      Complex.re_ofReal_mul,abs_mul,abs_of_nonneg hz,Finset.mul_sum]
  rw [fee,fee,hw,hl]
  ring



def beamAt (u τ ε : ℝ) (a : Field X) (i : Pair n) : Field X :=
  angleField (Sampling.sample n τ i.1*u/2) ε (Sampling.sample n ε i.2) a

def bundle (u τ ε : ℝ) (n : ℕ) (F : Test X m) (a : Field X) :
    Program X (Port m n) where
  I := Pair n × F.I
  fin := inferInstance
  coeff := fun i => combine i.1 * (F.coeff i.2:ℂ)
  input := fun i => send (F.mask i.2) i.1.1 (beamAt u τ ε a i.1)

variable {F : Test X m} {K : Kit m n τ}
omit [Fintype X] in
theorem batch_local (hf : F.Local Y) (ha : Local Y a) :
    (bundle u τ ε n F a).localTo Y :=
  fun i => bound_send _ _ _ (fun j p => (hf i.2 j p).2) (wave_bound ha)

omit [Fintype X] in
theorem batch_unitary (hf : F.Local Y) :
    (bundle u τ ε n F a).unitary :=
  fun i => pure_send _ _ _ (fun j p => (hf i.2 j p).1) (fun p => wave_pure _ _ _ _ p)

def massBound (F : Test X m) (n : ℕ) := Real.exp (6*n)*Real.exp (6*n)*F.variation

omit [Fintype X] in
theorem batch_mass :
    (bundle u τ ε n F a).variation ≤ massBound F n := by
  rw [Program.variation]
  change ∑ i : Pair n × F.I, ‖combine i.1 * (F.coeff i.2:ℂ)‖ ≤ _
  rw [Fintype.sum_prod_type]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right mass (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem wave_fee {z v : ℝ} (hs : Scale t u T R τ ε η n)
    (ht : 0 ≤ T) (ha : Slim a (η*ε*(τ*u/2)))
    (hz : z ∈ Set.Icc τ (2*τ)) (hv : v ∈ Set.Icc ε (2*ε)) :
    bill t u T (angleField (z*u/2) ε v a) * z ≤ budget t u T η a := by
  have hw : ‖(v:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs.he.trans_le hv.1)]
    exact hv.2.trans hs.he'.le
  obtain ⟨hz1,hz2,hz3⟩ := hs.sample_control ha hz
  have hh := hz3.turn_control (t:=t) (u:=u) hz1 hz2 hs.he (by linarith [hs.he'])
    hs.hη hs.hη' hw ht
  rw [turn_eq,scaled_fee (hs.hp.le.trans hz.1)] at hh
  exact hh



def tariff (t u T η : ℝ) (a : Field X) (Y : Finset X) (m : ℕ) (h : ℝ) :=
  16*|u| * Y.card * (m*h) + budget t u T η a

theorem batch_cost (hf : F.Local Y) (hs : Scale t u T R τ ε η n)
    (ht : 0 ≤ T) (ha : Slim a (η*ε*(τ*u/2))) :
    (bundle u τ ε n F a).cost t u T K.script ≤
      2 * massBound F n * Real.exp (tariff t u T η a Y m K.h.val) := by
  have h1 := mul_le_mul_of_nonneg_left (batch_mass (u:=u) (τ:=τ) (ε:=ε)
    (a:=a) (F:=F) (n:=n)) (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  rw [Program.cost,Program.variation,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  change expense t u T K.script (send (F.mask i.2) i.1.1 (beamAt u τ ε a i.1)) ≤ _
  refine (K.expense_le _ _ _ (hf i.2) hs.hR).trans (add_le_add le_rfl ?_)
  exact wave_fee hs ht ha (sample_mem hs.hn hs.hp.le (Nat.le_of_lt_succ i.1.1.isLt))
    (sample_mem hs.hn hs.he.le (Nat.le_of_lt_succ i.1.2.isLt))

def approximation (A : Operator X) (u τ ε : ℝ) (n : ℕ) (a : Field X) :=
  ∑ i : Pair n, combine i • moment A u a ((4*τ:ℝ):ℂ)
    (Sampling.sample n τ i.1) (Sampling.sample n ε i.2) ε

theorem batch_output (G : Lattice X) {Q : Operator X}
    (h : F.output G t u e K.h.val =
      Test.frame (-generator G t u e) (m*K.h.val/2) Q) :
    let A := -generator G t u e
    (bundle u τ ε n F a).output G t u e K.script * U A (-(duration K.script:ℂ)) =
      transport A ((4*τ:ℝ):ℂ) Q * approximation A u τ ε n a := by
  let A := -generator G t u e
  let x (i : Pair n) (l : F.I) := view G t u e K.script (send (F.mask l) i.1 (beamAt u τ ε a i))
  have ho : (bundle u τ ε n F a).output G t u e K.script =
      ∑ i : Pair n, combine i • ∑ l, (F.coeff l:ℂ) • x i l := by
    simp only [Finset.smul_sum,smul_smul,← Fintype.sum_prod_type']
    rfl
  dsimp only
  rw [ho,approximation,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm]
  dsimp only [x]
  rw [K.read_pulse F G t u e h,moment,pulse_eq G t u e]
  rfl


end Signal
end Record
end Hubbard.Electron

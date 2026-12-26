module

public import Hubbard.Read

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard.Electron
open Fermion
namespace Readout

open Rotations
variable {p : ProbabilityMeasure Axis}

open Record
variable {X : Type} [Fintype X] (G : Lattice X) (o : Ordering X)


open Record.Signal
variable (hp : Mixed.Uniform p)
include hp

theorem orth_x (q : ℝ) :
    ∫ d, wave q d*(nx d:ℂ) ∂ref p = 0 :=
  quarter_zero hp (by fun_prop) (by intro d; simp)

theorem orth_y (q : ℝ) :
    ∫ d, wave q d*(ny d:ℂ) ∂ref p = 0 :=
  quarter_zero hp (by fun_prop) (by intro d; simp)

theorem orth_xz (q : ℝ) :
    ∫ d, wave q d*(nx d:ℂ)*nz d ∂ref p = 0 :=
  quarter_zero hp (by fun_prop) (by intro d; simp)

theorem orth_yz (q : ℝ) :
    ∫ d, wave q d*(ny d:ℂ)*nz d ∂ref p = 0 :=
  quarter_zero hp (by fun_prop) (by intro d; simp)



open Cube.Polynomial
def emitter (p : ProbabilityMeasure Axis) (i : X) (α : ℝ) : Phase X :=
  ⟨i,avg p (3*α/2), 2*G.sign i*odd p (3*α/2)⟩

def mark (p : ProbabilityMeasure Axis) (i : X) (α : ℝ) :=
  3*G.sign i*trans p (3*α/2)

omit hp [Fintype X] in
theorem sign_abs (i : X) : |G.sign i| = 1 := by
  rcases mul_self_eq_one_iff.mp (G.unit i) with h|h <;> simp [h]

omit [Fintype X] in
theorem estimate_emitter (i : X) (α : ℝ) :
    |(emitter G p i α).a| ≤ 1 ∧ |(emitter G p i α).c| ≤ |α| := by
  refine ⟨abs_avg _,?_⟩
  unfold emitter
  dsimp only
  have h := abs_odd hp (3*α/2)
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [abs_mul,abs_mul,sign_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

omit [Fintype X] in
theorem estimate_mark (i : X) (α : ℝ) :
    |mark G p i α| ≤ 1 := by
  rw [mark,abs_mul,abs_mul,sign_abs,abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [abs_trans hp (3*α/2)]

theorem bare (i : X) (α : ℝ) :
    read G o p i (wave (3*α/2)) = Phase.op o (emitter G p i α) := by
  rw [formula G o i _ (cont_wave _),orth_x hp,orth_y hp,← avg_complex hp,← odd_complex hp]
  simp only [emitter,Phase.op,ordinary,zero_smul,zero_add,smul_smul,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 2
  ring



theorem neutral (i : X) :
    read G o p i (fun _ => 1) = 1 := by
  have h := bare G o hp i 0
  rw [mul_zero,zero_div,show wave 0 = fun _ => 1 from funext wave_zero] at h
  rw [h]
  simp [emitter,Phase.op,ordinary,odd_zero hp]

def coord (f : Axis → ℝ) (α : ℝ) (d : Axis) :=
  (3/2:ℂ) * (wave (3*α/2) d * f d)

omit hp in
@[fun_prop] theorem coord_cont {f : Axis → ℝ} (hf : Continuous f) (α : ℝ) :
    Continuous (coord f α) := by unfold coord;fun_prop

theorem horizontal (i : X) (α : ℝ) :
    read G o p i (coord nx α) = (mark G p i α:ℂ) • sx o i := by
  have h (q : ℝ) : (∫ d, wave q d*(nx d:ℂ)*nx d ∂ref p) = (trans p q:ℂ) := by
    simp_rw [mul_assoc,← sq]
    exact (trans_complex hp q).symm
  rw [formula G o i _ (coord_cont cont_x _)]
  simp only [coord,mul_assoc (3/2:ℂ),integral_const_mul,orth_x hp,quarter_cross hp,h,orth_xz hp,
    mark,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_smul,mul_zero,zero_smul,zero_add,add_zero]
  congr 1;ring



theorem lateral (i : X) (α : ℝ) :
    read G o p i (coord ny α) = (mark G p i α:ℂ) • sy o i := by
  have h (q : ℝ) : (∫ d, wave q d*(ny d:ℂ)*ny d ∂ref p) = (trans p q:ℂ) := by
    simp_rw [mul_assoc,← sq]
    exact (quarter_square hp q).trans (trans_complex hp q).symm
  have h' (q : ℝ) : (∫ d, wave q d*(ny d:ℂ)*nx d ∂ref p) = 0 := by
    rw [← quarter_cross hp q]
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    dsimp only;ring
  rw [formula G o i _ (coord_cont cont_y _)]
  simp only [coord,mul_assoc (3/2:ℂ),integral_const_mul,orth_y hp,h',h,orth_yz hp,
    mark,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_smul,mul_zero,zero_smul,zero_add,add_zero]
  congr 1;ring



theorem orient_x (i : X) : read G o p i (fun d => (3/2:ℂ)*nx d) =
    (G.sign i:ℂ) • sx o i := by
  have h := horizontal G o hp i 0
  have he : mark G p i 0 = G.sign i := by
    rw [mark,mul_zero,zero_div,trans_zero hp];ring
  rw [he] at h
  unfold coord at h
  simpa using h

theorem orient_y (i : X) : read G o p i (fun d => (3/2:ℂ)*ny d) =
    (G.sign i:ℂ) • sy o i := by
  have h := lateral G o hp i 0
  have he : mark G p i 0 = G.sign i := by
    rw [mark,mul_zero,zero_div,trans_zero hp];ring
  rw [he] at h
  unfold coord at h
  simpa using h


end Readout
end Hubbard.Electron

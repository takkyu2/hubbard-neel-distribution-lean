module

public import Hubbard.Lieb
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section
open Classical Filter Topology XY NormedSpace
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]

namespace Flow

def U (A : Op M) (t : ℝ) : Op M := exp (t • A)

theorem zero (A : Op M) : U A 0 = 1 := by simp [U]

theorem adj {A : Op M} (h : Aᴴ = -A) (t : ℝ) : (U A t)ᴴ = U (-A) t := by
  rw [U,← Matrix.star_eq_conjTranspose,star_exp,star_smul,Matrix.star_eq_conjTranspose,
    star_trivial,h,U]

theorem constant {f : ℝ → Op M} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0

theorem gate {A : Op M} (h : Aᴴ = -A) (t : ℝ) : IsGate (U A t) := by
  have hd (s : ℝ) : HasDerivAt (fun r => U (-A) r * U A r) 0 s := by
    simpa only [U,mul_neg,neg_mul,mul_assoc,neg_add_cancel]
      using! (hasDerivAt_exp_smul_const (-A) s).mul (hasDerivAt_exp_smul_const' A s)
  rw [IsGate,adj h,constant hd t,zero,zero,one_mul]

theorem fixes {A : Op M} {ψ : Wave M} (h : A *ᵥ ψ = 0) (t : ℝ) : U A t *ᵥ ψ = ψ := by
  let B : Op M := Matrix.of fun σ _ => ψ σ
  have hb : A * B = 0 := by
    ext i j : 1
    exact congrFun h i
  have hd (s : ℝ) : HasDerivAt (fun x => U A x * B) 0 s := by
    simpa only [U,mul_assoc,hb,mul_zero] using (hasDerivAt_exp_smul_const A s).mul_const B
  have hh := constant hd t
  rw [zero,one_mul] at hh
  funext σ
  exact Matrix.ext_iff.mpr hh σ σ

theorem solve {A : Op M} (ha : Aᴴ = -A) (f : ℝ → Op M)
    (h : ∀ t, HasDerivAt f (bracket (f t) A) t) (t : ℝ) : act (U A t) (f 0) = f t := by
  have hd (s : ℝ) : HasDerivAt (fun r => U A r * f r * U (-A) r) 0 s := by
    have hg := ((hasDerivAt_exp_smul_const A s).mul (h s)).mul
      (hasDerivAt_exp_smul_const' (-A) s)
    have he : (exp (s • A) * A * f s + exp (s • A) * bracket (f s) A) * exp (s • -A) +
        exp (s • A) * f s * (-A * exp (s • -A)) = 0 := by
      unfold bracket
      noncomm_ring
    rw [Pi.mul_apply,he] at hg
    exact hg
  have hh := constant hd t
  rw [zero,zero,one_mul,mul_one,← adj ha t] at hh
  rw [← hh,act,← mul_assoc,← mul_assoc,show (U A t)ᴴ * U A t = 1 from gate ha t,one_mul,
    mul_assoc,show (U A t)ᴴ * U A t = 1 from gate ha t,mul_one]

end Flow
end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY NormedSpace
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
namespace Hubbard.Electron
open Fermion
variable {M : Type} [Fintype M]

namespace Flow

variable {A B C : Op M}

theorem stay (ha : Aᴴ = -A) (h : bracket A B = 0) (t : ℝ) : act (U A t) B = B := by
  have he : bracket B A = 0 := by rw [bracket,sub_eq_zero]; exact (sub_eq_zero.mp h).symm
  exact solve ha (fun _ => B) (fun s => he.symm ▸ hasDerivAt_const s B) t

theorem plane (ha : Aᴴ = -A) (hb : bracket A B = -C) (hc : bracket A C = B) (t : ℝ) :
    act (U A t) B = (Real.cos t:ℂ) • B + (Real.sin t:ℂ) • C := by
  let f (s : ℝ) := Real.cos s • B + Real.sin s • C
  have h0 : f 0 = B := by simp [f]
  have hd (s : ℝ) : HasDerivAt f (bracket (f s) A) s := by
    have he : bracket (f s) A = (-Real.sin s) • B + Real.cos s • C := by
      have h : bracket (f s) A = -bracket A (f s) := by rw [bracket,bracket,neg_sub]
      rw [h]
      unfold f
      rw [← Complex.coe_smul,← Complex.coe_smul,bracket_add,bracket_smul,bracket_smul,hb,hc,
        Complex.coe_smul,Complex.coe_smul]
      simp [add_comm]
    rw [he]
    exact ((Real.hasDerivAt_cos s).smul_const B).add ((Real.hasDerivAt_sin s).smul_const C)
  rw [← h0,solve ha _ hd,Complex.coe_smul,Complex.coe_smul]
  rw [h0]

theorem reverse (ha : Aᴴ = -A) (hb : bracket A B = -C) (hc : bracket A C = B) (t : ℝ) :
    act (U A t) C = (Real.cos t:ℂ) • C - (Real.sin t:ℂ) • B := by
  have hn : bracket A (-B) = C := by
    rw [bracket,mul_neg,neg_mul,neg_sub_neg,← neg_sub,show A*B - B*A = -C from hb,neg_neg]
  simpa [sub_eq_add_neg] using plane (B:=C) (C := -B) ha (by rw [hc,neg_neg]) hn t

end Flow

theorem act_chain (U V A : Op M) : act (U * V) A = act V (act U A) := by
  simp only [act,Matrix.conjTranspose_mul,mul_assoc]

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

variable (o : Ordering X)

def meridian : Operator X := (1/2:ℂ) • (TotalPlus o - TotalMinus o)
def azimuth : Operator X := (Complex.I/2) • (N o true - N o false)

theorem meridian_adj : (meridian o)ᴴ = -meridian o := by
  simp [meridian,Matrix.conjTranspose_smul,adj_TotalPlus,adj_TotalMinus,← smul_neg]

theorem azimuth_adj : (azimuth o)ᴴ = -azimuth o := by
  simp [azimuth,Matrix.conjTranspose_smul,adj_N,star_div₀,neg_div]

theorem bdiff {M : Type} [Fintype M] (A B C : Op M) (z : ℂ) :
    bracket (z • (A-B)) C = z • (bracket A C - bracket B C) := by
  simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,smul_sub]
  abel

theorem lower_z (i : X) : bracket (TotalMinus o) (sz o i) = minus o i := by
  simp only [sz,bracket_smul,bracket_sub,n,comm_minus,minus,ite_true,
    Bool.false_eq_true,ite_false,zero_sub,sub_zero]
  module

theorem lower_plus (i : X) : bracket (TotalMinus o) (plus o i) = (-2:ℂ) • sz o i := by
  simp only [plus,comm_minus,sz,n,ite_true,Bool.false_eq_true,ite_false]
  module

theorem lower_lower (i : X) : bracket (TotalMinus o) (minus o i) = 0 := by
  simp [minus,comm_minus]

theorem meridian_z (i : X) : bracket (meridian o) (sz o i) = -sx o i := by
  rw [meridian,bdiff,plus_z,lower_z,sx]
  module

theorem meridian_x (i : X) : bracket (meridian o) (sx o i) = sz o i := by
  simp only [meridian,bdiff,sx,bracket_smul,bracket_add,plus_raise,plus_lower,lower_plus,lower_lower]
  module

theorem meridian_y (i : X) : bracket (meridian o) (sy o i) = 0 := by
  simp only [meridian,bdiff,sy,bracket_smul,bracket_sub,plus_raise,plus_lower,lower_plus,lower_lower]
  module

theorem azimuth_x (i : X) : bracket (azimuth o) (sx o i) = -sy o i := by
  simp only [azimuth,bdiff,sx,sy,bracket_smul,bracket_add,plus,minus,N_bracket,ite_true,
    Bool.false_eq_true,Bool.true_eq_false,ite_false]
  module

theorem azimuth_y (i : X) : bracket (azimuth o) (sy o i) = sx o i := by
  rw [azimuth,bdiff,sy,bracket_smul,bracket_smul,← smul_sub,smul_smul,
    show Complex.I/2 * (-Complex.I/2) = (1/4 : ℂ) by
      rw [div_mul_div_comm,mul_neg,Complex.I_mul_I]; norm_num]
  simp only [sx,bracket_sub,plus,minus,N_bracket,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false]
  module

theorem azimuth_z (i : X) : bracket (azimuth o) (sz o i) = 0 := by
  simp [azimuth,bdiff,sz,n,bracket_smul,bracket_sub,N_bracket]

variable {o} {ψ : Ket X}

theorem Singlet.meridian (h : Singlet o ψ) : Electron.meridian o *ᵥ ψ = 0 := by
  rw [Electron.meridian,Matrix.smul_mulVec,Matrix.sub_mulVec,h.1,h.2,sub_zero,smul_zero]

theorem Singlet.azimuth (h : Singlet o ψ) : Electron.azimuth o *ᵥ ψ = 0 := by
  rw [Electron.azimuth,Matrix.smul_mulVec,← total_bracket,bracket,Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h.1,h.2,Matrix.mulVec_zero,Matrix.mulVec_zero,
    sub_zero,smul_zero]

end Hubbard.Electron

noncomputable section
open Classical Filter Topology XY
open scoped ComplexConjugate Matrix
namespace Hubbard.Electron
open Fermion

variable {X : Type} [Fintype X]

def Direction (a : ℝ × ℝ × ℝ) := a.1^2 + a.2.1^2 + a.2.2^2 = 1

theorem Direction.polar {a : ℝ × ℝ × ℝ} (h : Direction a) :
    ∃ θ φ : ℝ, Real.sin θ * Real.cos φ = a.1 ∧ Real.sin θ * Real.sin φ = a.2.1 ∧
      Real.cos θ = a.2.2 := by
  let z : ℂ := ⟨a.1,a.2.1⟩
  let w : ℂ := ⟨a.2.2,‖z‖⟩
  have hw : ‖w‖ = 1 := by
    have hh : ‖w‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change a.2.2*a.2.2 + ‖z‖ * ‖z‖ = 1
      rw [← sq ‖z‖,Complex.sq_norm,Complex.normSq_apply]
      unfold Direction at h
      dsimp [z]
      linarith
    nlinarith [norm_nonneg w]
  have hs : Real.sin w.arg = ‖z‖ := by simpa only [hw,one_mul] using w.norm_mul_sin_arg
  exact ⟨w.arg,z.arg,by rw [hs]; exact z.norm_mul_cos_arg,by rw [hs]; exact z.norm_mul_sin_arg,
    by simpa only [hw,one_mul] using w.norm_mul_cos_arg⟩

variable (o : Ordering X)

def rotateSpin (θ φ : ℝ) : Operator X := Flow.U (meridian o) θ * Flow.U (azimuth o) φ

theorem rotateSpin_gate (θ φ : ℝ) : IsGate (rotateSpin o θ φ) :=
  (Flow.gate (meridian_adj o) θ).mul (Flow.gate (azimuth_adj o) φ)

theorem rotateSpin_z (θ φ : ℝ) (i : X) :
    act (rotateSpin o θ φ) (sz o i) =
      ((Real.sin θ * Real.cos φ:ℝ):ℂ) • sx o i + ((Real.sin θ * Real.sin φ:ℝ):ℂ) • sy o i +
      (Real.cos θ:ℂ) • sz o i := by
  rw [rotateSpin,act_chain,Flow.plane (meridian_adj o) (meridian_z o i) (meridian_x o i),act_add,
    act_smul,act_smul,Flow.stay (azimuth_adj o) (azimuth_z o i),
    Flow.plane (azimuth_adj o) (azimuth_x o i) (azimuth_y o i)]
  rw [smul_add,smul_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_mul,add_comm]

theorem act_staggered (G : Lattice X) (U : Operator X) (A : X → Operator X) :
    act U (staggered G A) = staggered G (fun i => act U (A i)) := by
  simp only [staggered,average,act_smul,act_sum]

theorem Direction.gate {a : ℝ × ℝ × ℝ} (ha : Direction a) :
    ∃ U : Operator X, IsGate U ∧ (∀ ψ, Singlet o ψ → U *ᵥ ψ = ψ) ∧
      ∀ G : Lattice X, act U (Mz G o) = along G o a := by
  obtain ⟨θ,φ,hx,hy,hz⟩ := ha.polar
  refine ⟨_,rotateSpin_gate o θ φ,?_,?_⟩
  · intro ψ h
    rw [rotateSpin,← Matrix.mulVec_mulVec,Flow.fixes h.azimuth,Flow.fixes h.meridian]
  intro G
  simp only [Mz,act_staggered,rotateSpin_z,hx,hy,hz,stag_add,stag_smul,along,Mx,My]

theorem Singlet.along_eq {o : Ordering X} {ψ : Ket X} (h : Singlet o ψ)
    (G : Lattice X) {a : ℝ × ℝ × ℝ} (ha : Direction a) (k : ℕ) :
    ev ψ (along G o a ^ k) = ev ψ (Mz G o ^ k) := by
  obtain ⟨U,hU,hψ,ha'⟩ := ha.gate o
  rw [← ha' G,← Gate.mean hU,hψ ψ h]

end Hubbard.Electron

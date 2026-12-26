module

public import Hubbard.Program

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
open Pieces Script

def cc : Op X →+* Op X := (starRingEnd ℂ).mapMatrix

theorem cc_at (A : Op X) (i j : Config X) : cc A i j = conj (A i j) := rfl

theorem cc_smul (z : ℂ) (A : Op X) : cc (z • A) = conj z • cc A := by
  ext i j : 1
  simp only [cc_at,Matrix.smul_apply,smul_eq_mul,map_mul]

theorem cc_rsmul (x : ℝ) (A : Op X) : cc (x • A) = x • cc A := by
  rw [← Complex.coe_smul,cc_smul,Complex.conj_ofReal,Complex.coe_smul]

theorem cc_cc (A : Op X) : cc (cc A) = A := by
  ext i j : 1
  simp [cc_at]

theorem cc_star (A : Op X) : cc (star A) = star (cc A) := by
  ext i j : 1
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,cc_at,Complex.star_def]

theorem cc_mono {A B : Op X} (hab : A ≤ B) : cc A ≤ cc B := by
  obtain ⟨D,h⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
  rw [← sub_nonneg,← map_sub,h,map_mul,cc_star]
  exact star_mul_self_nonneg _

theorem cc_le (A : Op X) : ‖cc A‖ ≤ ‖A‖ := by
  have h : star A * A ≤ algebraMap ℝ (Op X) (‖A‖ * ‖A‖) :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) (star_mul_self_nonneg A)).mp
      CStarRing.norm_star_mul_self.le
  have ht := cc_mono h
  rw [map_mul,cc_star,Algebra.algebraMap_eq_smul_one,cc_rsmul,map_one,
    ← Algebra.algebraMap_eq_smul_one,← CStarAlgebra.norm_le_iff_le_algebraMap _
      (by positivity) (star_mul_self_nonneg _),CStarRing.norm_star_mul_self] at ht
  nlinarith [norm_nonneg A]

theorem cc_norm (A : Op X) : ‖cc A‖ = ‖A‖ :=
  le_antisymm (cc_le A) (by simpa only [cc_cc] using cc_le (cc A))

theorem cc_exp (A : Op X) : cc (exp A) = exp (cc A) := by
  let +nondep : NormedAlgebra ℚ (Op X) := .restrictScalars ℚ ℝ _
  apply map_exp
  exact continuous_id.matrix_map (continuous_star : Continuous (fun z : ℂ => star z))

theorem cc_c (o : Order X) (i : X) (b : Bool) : cc (c o i b) = c o i b := by
  ext σ τ : 1
  rw [cc_at]
  have hx : (c o i b *ᵥ Pi.single τ 1) σ = c o i b σ τ := by
    rw [Matrix.mulVec_single]
    simp
  rw [← hx,c_action]
  simp [Pi.single_apply,apply_ite conj,((before_sign o i).wave.real)]



theorem cc_pin (i : X) (b : Bool) : cc (pin i b) = pin i b := by
  cases b <;> simp [pin,density,E,cc_c]

theorem cc_cp (A : Op X) : cc (cp A) = cp (cc A) := by
  ext i j : 1
  simp [cc_at,cp]

theorem cc_bilinear (o : Ordering X) (i : X) (s : Bool) (j : X) (b : Bool) :
    cc (bilinear o i s j b) = bilinear o i s j b := by
  simp [bilinear,create,destroy,cc_c]

theorem cc_twist (o : Ordering X) (i j : X) :
    cc (Current.twist o i j) = Current.twist o i j := by
  simp [Current.twist,plus,minus,cc_bilinear]

theorem cc_gen (G : Lattice X) (t u e : ℝ) :
    cc (generator G t u e) = generator G t u e := by
  simp only [generator,legs,H,hopping,link,doublons,N,n,cc_smul,cc_bilinear,map_add,
    map_sub,map_mul,map_sum,map_one,map_div₀,map_neg,map_ofNat,Complex.conj_ofReal]

theorem cc_tilt (G : Lattice X) (t u e : ℝ) (f : Field X) :
    cc (tilt G t u e f) = tilt G t u e (fun p => conj (f p)) := by
  simp only [tilt,addField,cc_gen,cc_smul,cc_cp,cc_pin,map_add,map_sub,map_sum,map_one,
    map_div₀,map_neg,map_ofNat,Complex.conj_ofReal]

theorem cc_device (f : Field X) : cc (device f) = (device f)ᴴ := by
  simp [device,cc_smul,cc_cp,cc_pin,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    pin_self]

variable {D : Type} (G : Lattice X) (t u e : ℝ)

theorem cc_view (w : Script D) (v : Input X D) :
    cc (view G t u e w v) = view G t u e w (mirror v) := by
  induction w with
  | nil => simp [view]
  | cons f w ih =>
    simp only [view,List.map_cons,List.prod_cons,map_mul] at ih ⊢
    rw [ih,Flow.U,cc_exp,cc_rsmul,cc_tilt]
    rfl

theorem Program.cc_output (w : Script D) (M : Program X D) :
    cc (M.output G t u e w) = M.opposite G t u e w := by
  simp [output,opposite,cc_smul,cc_view]



open Motion

def pair (A : Operator X) := Complex.I • (A + cc A)

def residual (w : Script D) (M : Program X D) (A : Operator X) :=
  let B := -generator G t u e
  transport B ((duration w/2:ℝ):ℂ) A - M.output G t u e w * U B (-(duration w:ℂ))

theorem transport_pair (s : ℝ) (A : Operator X) :
    transport (-generator G t u e) s (pair A) =
      pair (transport (-generator G t u e) s A) := by
  simp only [transport,pair,map_mul,U,cc_exp,cc_smul,map_neg,Complex.conj_ofReal,cc_gen,
    mul_smul_comm,smul_mul_assoc,add_mul,mul_add]

theorem pair_norm (A : Operator X) : ‖pair A‖ ≤ 2*‖A‖ := by
  rw [pair,norm_smul,Complex.norm_I,one_mul,two_mul]
  exact (norm_add_le ..).trans_eq (by rw [cc_norm])

theorem err_le (w : Script D) (M : Program X D) (A : Operator X) :
    M.err G t u e w (pair A) ≤ 2 * ‖residual G t u e w M A‖ := by
  convert pair_norm (residual G t u e w M A) using 2
  rw [residual,Program.err,transport_pair]
  simp only [pair,map_sub,map_mul,U,cc_exp,cc_smul,map_neg,Complex.conj_ofReal,
    Program.cc_output,cc_gen,add_mul,sub_add_sub_comm,smul_sub]

end Signal
end Record
end Hubbard.Electron

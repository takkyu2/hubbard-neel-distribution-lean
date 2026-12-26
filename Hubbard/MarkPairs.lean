module

public import Hubbard.TiltSymbols
public import Hubbard.FixedSeed

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory Finset
open XY hiding single energy term
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Hubbard
open Fermion Electron Electron.Readout Electron.Exchange Record Rotations LocalTurn
namespace Seed
variable {L N : ℕ} {he : Even (L+3)} {he' : Even (N+3)} {hN : N+3 ≤ L+3}
    {p : ProbabilityMeasure Axis} {F : Finset Cell}
local notation "Y" => Site L
local notation "ω" => spinOrder Y
variable {x i j : Y}

def innerMark (d e : Axis) := mx d*mx e + my d*my e + mz d*mz e

theorem innerMark_self (d : Axis) : innerMark d d = 9/4 := by
  simpa only [innerMark,sq] using m_norm d

theorem innerMark_bound (d e : Axis) : |innerMark d e| ≤ 9/4 := by
  unfold innerMark
  rw [abs_le]
  constructor
  · linarith only [m_norm d,m_norm e,sq_nonneg (mx d + mx e),sq_nonneg (my d + my e),
      sq_nonneg (mz d + mz e)]
  linarith only [m_norm d,m_norm e,sq_nonneg (mx d - mx e),sq_nonneg (my d - my e),
    sq_nonneg (mz d - mz e)]

def pairRecord (i j : Y) (r : Space Y) := innerMark (r i) (r j)

@[fun_prop] theorem pairRecord_cont (i j : Y) : Continuous (pairRecord i j) := by
  unfold pairRecord innerMark
  fun_prop

theorem measure_pair (he : Even (L+3)) (hp : Mixed.Uniform p) (i j : Y) :
    quantize (squareBox he) ω p (fun r => (pairRecord i j r:ℂ)) =
      ((Torus.sign i*Torus.sign j:ℝ):ℂ) • physical i j := by
  by_cases h : i = j
  · subst j
    simp only [pairRecord,innerMark_self,Torus.sign_sq,Complex.ofReal_one,one_smul,
      physical,ite_true,Complex.ofReal_div,Complex.ofReal_ofNat]
    have hh := quant_scale (squareBox he) ω p (fun _ => 1) (9/4:ℂ)
    simpa only [mul_one,normalized (squareBox he) ω hp] using hh
  have aux (m : Axis → ℝ) (hm : Continuous m) :=
    Readout.two (squareBox he) ω hp (fun d => (m d:ℂ)) (fun d => (m d:ℂ)) (by fun_prop) (by fun_prop) i j h
  simp only [pairRecord,innerMark,Complex.ofReal_add,Complex.ofReal_mul]
  rw [quant_add _ _ _ (by fun_prop) (by fun_prop),quant_add _ _ _ (by fun_prop) (by fun_prop),
    aux mx cont_mx,aux my cont_my,aux mz cont_mz,xspin _ _ hp,xspin _ _ hp,
    yspin _ _ hp,yspin _ _ hp,orient_z _ _ hp,orient_z _ _ hp,physical,ite_eq_right h,bare_eq h]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add]
  rw [mul_comm (↑((squareBox he).sign j):ℂ)]
  rfl

theorem pair_rep (he : Even (L+3)) (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p)) (i j : Y) :
    Represents (squareBox he) ω p (pairRecord i j) (((Torus.sign i*Torus.sign j:ℝ):ℂ) • physical i j) (9/4) := by
  refine represents hp hm (by norm_num) (pairRecord_cont i j) (fun _ => innerMark_bound _ _)
    (Z:={i,j}) ((card_insert_le _ _).trans (by simp)) ?_ (measure_pair he hp i j)
  intro r r' h
  simp only [pairRecord,h i (by simp),h j (by simp)]

theorem insert_sign (he : Even (L+3)) (x : Y) (hN : N+3 ≤ L+3) (y : Site N) :
    Torus.sign (insertBox x hN y) = Torus.sign x * Torus.sign y := by
  have hh : insertBox x hN y = x + project L (liftSite N y) := by
    simp [insertBox,Tile.node,project,liftSite]
  rw [hh,Torus.sign_add he,Torus.sign_project he]
  rfl

theorem shift_sign (he : Even (L+3)) (he' : Even (N+3)) (x : Y) (hN : N+3 ≤ L+3)
    (y : Site N) (i j : Cell) :
    Torus.sign (insertBox x hN (shiftMap N y i)) * Torus.sign (insertBox x hN (shiftMap N y j)) =
      Square.stagger i * Square.stagger j := by
  simp only [insert_sign he,shiftMap,Torus.sign_add he',Torus.sign_project he']
  rw [mul_mul_mul_comm,Torus.sign_sq,one_mul,mul_mul_mul_comm,Torus.sign_sq,one_mul]

def localRead (F : Finset Cell) (f : Cell → Y) (r : Space Y) :=
  ((F.card:ℝ)^2)⁻¹ * ∑ i ∈ F, ∑ j ∈ F, pairRecord (f i) (f j) r

def squareRead (F : Finset Cell) (x : Y) (hN : N+3 ≤ L+3) (r : Space Y) :=
  ∑ y : Site N, localRead F (insertBox x hN ∘ shiftMap N y) r

def countRead {ι : Type} (F : Finset Cell) (G : Finset ι) (x : ι → Y)
    (hN : N+3 ≤ L+3) (r : Space Y) :=
  ∑ j ∈ G, squareRead F (x j) hN r

theorem localRead_rep (he : Even (L+3)) (he' : Even (N+3)) (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p)) (hF : F.Nonempty)
    (x : Y) (hN : N+3 ≤ L+3) (y : Site N) :
    let f := insertBox x hN ∘ shiftMap N y
    Represents (squareBox he) ω p (localRead F f) (patch F physical f) (9/4) := by
  let f := insertBox x hN ∘ shiftMap N y
  have hr (i j : Cell) := pair_rep he hp hm (f i) (f j)
  simp only [f,Function.comp_apply,shift_sign he he'] at hr
  have hh := Represents.uniform hp (I:=F) (fun i _ => Represents.uniform hp (I:=F)
    fun j _ => hr i j)
  refine (hh.smul ((F.card:ℝ)^2)⁻¹).congr (fun _ => rfl) rfl ?_
  have h : (F.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hF).ne'
  rw [abs_of_nonneg (by positivity)]
  field_simp

theorem squareRead_rep (he : Even (L+3)) (he' : Even (N+3)) (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p)) (hF : F.Nonempty)
    (x : Y) (hN : N+3 ≤ L+3) :
    Represents (squareBox he) ω p (squareRead F x hN) (board F physical (insertBox x hN))
      (XY.volume N * (9/4)) := by
  have hh := Represents.uniform hp (I:=univ)
    fun y _ => localRead_rep he he' hp hm hF x hN y
  rw [card_univ] at hh
  exact hh

theorem countRead_rep (he : Even (L+3)) (he' : Even (N+3)) (hp : Mixed.Uniform p)
    (hm : MeasurePreserving opposite (ref p) (ref p)) (hF : F.Nonempty)
    {ι : Type} (G : Finset ι) (x : ι → Y) (hN : N+3 ≤ L+3) :
    Represents (squareBox he) ω p (countRead F G x hN) (tally F G x hN)
      ((G.card * XY.volume N)*(9/4)) := by
  rw [mul_assoc]
  exact Represents.uniform hp (I:=G) fun j _ => squareRead_rep he he' hp hm hF (x j) hN

end Seed
end Hubbard

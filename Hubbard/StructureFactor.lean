module

public import Hubbard.Fourier
public import XXZ.Checkerboard

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

/-- One-component structure factor in the original, unstaggered spin convention. -/
def zz (ω : State) (x y : Cell) : ℝ :=
  joint ω x y - ((corr ω x x).re + (corr ω y y).re) / 2 + 1/4

def longitudinal (ω : State) : Cell → ℝ := zz ω 0

variable {ω : State}

theorem zz_eq (h : TI ω) (x y : Cell) :
    zz ω x y = joint ω x y - rho ω + 1/4 := by
  have he (z : Cell) : (corr ω z z).re = rho ω := diag_pair h z
  rw [zz,he,he,add_self_div_two]

theorem longitudinal_diff (h : TI ω) (x y : Cell) :
    longitudinal ω (y-x) = zz ω x y := by
  have hj := joint_shift h x (y-x)
  rw [add_sub_cancel] at hj
  rw [longitudinal,zz_eq h,zz_eq h,hj]

theorem longitudinal_zero (h : TI ω) : longitudinal ω 0 = 1/4 := by
  rw [longitudinal,zz_eq h,joint_diag h,sub_self,zero_add]

theorem longitudinal_gram (h : TI ω) : Gram.IsKernel (longitudinal ω) := by
  intro F
  let f := inPatch F
  refine ⟨_,spinZ,h.1.valid.rep f,?_⟩
  intro i j
  rw [spin_adjoint,spinZ_pair h,longitudinal_diff h,zz_eq h]
  rfl

theorem gram_symmetric {f : Cell → ℝ} (h : Gram.IsKernel f) (x : Cell) : f (-x) = f x := by
  let F : Finset Cell := {0,x}
  let i : F := ⟨0,by simp [F]⟩
  let j : F := ⟨x,by simp [F]⟩
  obtain ⟨m,A,hm,he⟩ := h F
  have ha := hm.adj ((A i)ᴴ * A j)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at ha
  simpa only [Complex.conj_re,he,show i.val = 0 from rfl,show j.val = x from rfl,zero_sub,sub_zero]
    using congrArg Complex.re ha

theorem gram_positive {f : Cell → ℝ} (h : Gram.IsKernel f) : Fourier.Positive f := by
  intro F v
  obtain ⟨m,A,hm,he⟩ := h F
  have hp := hm.square (∑ i, (v i : ℂ) • A i)
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    moment_sum, moment_smul, Complex.re_sum, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,he] at hp
  rw [Finset.sum_comm] at hp
  simpa only [mul_assoc,mul_left_comm] using hp

theorem longitudinal_spectrum (h : TI ω) : ∃ μ, Spectrum (longitudinal ω) μ :=
  Fourier.exists_spectrum (gram_positive (longitudinal_gram h))
    (gram_symmetric (longitudinal_gram h)) (longitudinal_zero h)

theorem box_eq (n : ℕ) : Square.square n = Fourier.box (n+2) := by
  rw [square_eq]
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    have hy₁ : y.1.val < n+3 := ZMod.val_lt _
    have hy₂ : y.2.val < n+3 := ZMod.val_lt _
    simp only [Fourier.box,Finset.mem_product,Finset.mem_Icc,liftSite,Function.Embedding.coeFn_mk]
    omega
  rw [Fourier.box_size,Finset.card_map,Finset.card_univ]
  simp [Site,Coord,sq,ZMod.card]

theorem meanSquare_eq (h : TI ω) (F : Finset Cell) :
    Fourier.meanSquare (longitudinal ω) F = checkerWindow ω F := by
  have he (x y : Cell) : stagger (y-x) * longitudinal ω (y-x) = checkerCorr ω x y := by
    rw [stagger_sub,longitudinal_diff h]
    rfl
  simp only [Fourier.meanSquare, checkerWindow, ← he, stagger]

theorem spectrum_atom {μ : Measure Brillouin} (h : TI ω) (hm : Spectrum (longitudinal ω) μ) :
    μ.real {Q} = bz ω := by
  have ha := (Fourier.atom hm).comp (tendsto_add_atTop_nat 2)
  simp only [Function.comp_def,←box_eq,meanSquare_eq h] at ha
  exact tendsto_nhds_unique ha (bz_limit h)

end Hubbard

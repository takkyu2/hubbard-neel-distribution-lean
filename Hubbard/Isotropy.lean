module

public import Hubbard.SpinSpec

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

variable {ω : State}

theorem isotropic_half (h : Local ω) (hi : Isotropic ω) : rho ω = 1/2 := by
  have he := spin_number (a := 0) (b := 1) h (by norm_num)
  rw [hi.meridian _ _ (by norm_num)] at he
  linarith

theorem xx_longitudinal (h : Local ω) (hi : Isotropic ω) (x y : Cell) :
    xx ω x y = zz ω x y := by
  let c := Real.sqrt (1/2)
  have hc : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hb : (c:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,hc]; push_cast; rfl
  have he := hi.meridian c c (by linarith)
  have ht : xx (spin c c ω) x y = zz ω x y := by
    simp only [xx,zz,corr,joint,spin,prependWord,List.cons_append,List.nil_append,
      Bool.not_true,Bool.not_false,← sq,hb,h.valid.unit]
    simp [Complex.mul_re]
    ring
  rwa [he] at ht

theorem vanish_double (hi : Isotropic ω) (x y : Cell) (b : Bool) :
    ω [(x,b),(y,b)] = 0 := by
  have he := congrFun (hi.azimuth Complex.I Complex.norm_I) [(x,b),(y,b)]
  cases b <;> simp [phase,rotate,wordPhase] at he <;> linear_combination -he / 2

theorem isotropic_pair (h : TI ω) (hi : Isotropic ω) (x y : Cell) :
    (corr ω x y).re = 2 * zz ω x y := by
  by_cases he : x = y
  · subst y
    have hp : (corr ω x x).re = rho ω := diag_pair h x
    rw [hp,zz_eq h,joint_diag h,isotropic_half h.1 hi]
    norm_num
  have hh : (ω [(x,false),(y,true)]).re = (corr ω x y).re := local_holes_pair h.1 he
  have ha := xx_longitudinal h.1 hi x y
  rw [xx,vanish_double hi,vanish_double hi,zero_add,add_zero,Complex.add_re,hh] at ha
  unfold corr at *
  linarith

theorem spin_spectrum (h : TI ω) (hi : Isotropic ω) :
    (∃ μ, Spectrum (xx ω 0) μ) ∧
    ∀ μ, Spectrum (xx ω 0) μ → μ.real Set.univ = 1/4 ∧ μ.real {Q} = bz ω := by
  rw [show xx ω 0 = longitudinal ω from funext (xx_longitudinal h.1 hi 0)]
  refine ⟨longitudinal_spectrum h,fun μ hm => ⟨?_,spectrum_atom h hm⟩⟩
  rw [Fourier.total_mass hm,longitudinal_zero h]

end Hubbard

module

public import Hubbard.Isotropy

@[expose] public section
noncomputable section
open Classical Filter Topology MeasureTheory XY
open scoped ComplexConjugate Matrix
namespace Hubbard
open XY.Square

variable {ω : State}

def ε (x : Cell) := (stagger x : ℂ)

def gauge (ω : State) : State := rotate ε ω

def evenPart (ω : State) : State := midpoint ℝ ω (phase (-1) ω)

def translateGauge (ω : State) : State := gauge (evenPart ω)

theorem ε_norm (x) : ‖ε x‖ = 1 := by simp [ε,stagger_abs]

theorem ε_conj (x) : conj (ε x) = ε x := Complex.conj_ofReal _

theorem ε_square (x) : ε x * ε x = 1 := by
  rw [ε,← Complex.ofReal_mul,stagger_unit,Complex.ofReal_one]

theorem ε_add (x y) : ε (x+y) = ε x * ε y := by
  rw [ε,ε,ε,stagger_add,Complex.ofReal_mul]

theorem gauge_twice (ω) : gauge (gauge ω) = ω := by
  simpa only [gauge,show (fun x => conj (ε x)) = ε from funext ε_conj]
    using rotate_inv ε ε_norm ω

theorem phase_ti (h : TI ω) {z : ℂ} (hz : ‖z‖ = 1) : TI (phase z ω) :=
  Stationary.rotate (S := plane) (q := fun _ => z) h (fun _ => hz) (fun _ _ => rfl)

theorem gauge_shift (x : Cell) (w : Word Cell) :
    wordPhase ε (relabel (x + ·) w) = wordPhase ε w * wordPhase (fun _ => ε x) w := by
  induction w with
  | nil => simp [wordPhase]
  | cons p l ih =>
    obtain ⟨i,b⟩ := p
    cases b <;>
      simp only [relabel_cons,wordPhase,List.map_cons,List.prod_cons,Bool.false_eq_true,ite_true,
        ite_false,ε_conj,ε_add] at ih ⊢ <;> rw [ih] <;> ring

theorem gauge_ti (h : TI ω) (hi : phase (-1) ω = ω) : TI (gauge ω) := by
  refine ⟨h.1.valid.rotate ε_norm,?_⟩
  intro x w
  have hp : phase (ε x) ω = ω := by
    rcases mul_self_eq_one_iff.mp (ε_square x) with he | he
    · rw [he]
      funext u
      rw [phase,rotate,phase_constant (by norm_num : ‖(1:ℂ)‖ = 1),one_zpow,one_mul]
    exact he ▸ hi
  change wordPhase ε _ * ω _ = wordPhase ε _ * ω _
  rw [gauge_shift,h.2,mul_assoc]
  exact congrArg (_ * ·) (congrFun hp w)

theorem midpoint_apply (ω η : State) (w : Word Cell) :
    midpoint ℝ ω η w = (ω w + η w) / 2 := by
  simp [midpoint_eq_smul_add,Complex.real_smul,div_eq_inv_mul,mul_add]

theorem midpoint_ti {η : State} (h : TI ω) (k : TI η) : TI (midpoint ℝ ω η) := by
  refine ⟨valid_convex.midpoint_mem h.1 k.1,fun x w => ?_⟩
  rw [midpoint_apply,midpoint_apply,h.2,k.2]

theorem even_ti (h : TI ω) : TI (evenPart ω) :=
  midpoint_ti h (phase_ti h (by simp))

theorem even_inv (ω : State) : phase (-1) (evenPart ω) = evenPart ω := by
  have hi : phase (-1) (phase (-1) ω) = ω := by
    simpa [phase] using rotate_inv (fun _ => (-1 : ℂ)) (by simp) ω
  funext w
  have he := congrFun hi w
  simp only [phase,rotate] at he
  simp only [evenPart,midpoint_apply,phase,rotate,← mul_div_assoc,mul_add,he]
  ring

theorem translateGauge_ti (h : TI ω) : TI (translateGauge ω) :=
  gauge_ti (even_ti h) (even_inv ω)

theorem even_fixed (hi : phase (-1) ω = ω) : translateGauge ω = gauge ω := by
  rw [translateGauge,evenPart,hi,midpoint_self]

theorem even_neutral (ω : State) (w) (h : charge w = 0) : evenPart ω w = ω w := by
  rw [evenPart,midpoint_apply,phase_neutral (by simp) _ _ h,add_self_div_two]

theorem gauge_corr (ω : State) (x y : Cell) :
    corr (gauge ω) x y = ε x * ε y * corr ω x y := by
  simp [corr,gauge,rotate,wordPhase,ε_conj]

theorem gauge_joint (ω : State) (x y : Cell) :
    joint (gauge ω) x y = joint ω x y := by
  simp only [joint,gauge,rotate,wordPhase,List.map_cons,List.prod_cons,List.map_nil,
    List.prod_nil,mul_one,Bool.false_eq_true,ite_true,ite_false,ε_conj,ε_square,one_mul]

theorem gauge_zz (ω : State) (x y : Cell) : zz (gauge ω) x y = zz ω x y := by
  simp only [zz,gauge_joint,gauge_corr,ε_square,one_mul]

theorem checked_corr (ω : State) (x y : Cell) :
    corr (translateGauge ω) x y = ε x * ε y * corr ω x y := by
  rw [translateGauge,gauge_corr,corr,corr,even_neutral _ _ (by simp [charge])]

theorem checked_joint (ω : State) (x y : Cell) :
    joint (translateGauge ω) x y = joint ω x y := by
  rw [translateGauge,gauge_joint,joint,joint,even_neutral _ _ (by simp [charge])]



theorem checked_rho (ω : State) : rho (translateGauge ω) = rho ω := by
  change (corr (translateGauge ω) 0 0).re = (corr ω 0 0).re
  rw [checked_corr,ε_square,one_mul]

theorem checked_bond (ω : State) (a : Bool) :
    (corr (translateGauge ω) 0 (step a)).re = -(corr ω 0 (step a)).re := by
  simp [checked_corr,ε]

theorem heis_ti (h : TI ω) :
    heisEnergy ω = ∑ a : Bool, (corr ω 0 (step a)).re + pairs ω - 2 * rho ω + 1/2 := by
  simp only [heisEnergy,pairs,zz_eq h,Fintype.sum_bool]
  ring

/-- The competitor need not have any spin-rotation symmetry. -/
theorem forward_energy (h : TI ω) :
    Square.densityEnergy (1/2) 1 2 (translateGauge ω) = heisEnergy ω - 1/2 := by
  rw [Square.densityEnergy,heis_ti h]
  simp only [pairs,checked_bond,checked_rho,checked_joint,Fintype.sum_bool]
  ring

theorem reverse_energy (h : TI ω) :
    heisEnergy (translateGauge ω) = Square.densityEnergy (1/2) 1 2 ω + 1/2 := by
  rw [Square.densityEnergy,heis_ti (translateGauge_ti h)]
  simp only [pairs,checked_bond,checked_rho,checked_joint,Fintype.sum_bool]
  ring

theorem heis_to_square (h : HeisMin ω) : Square.Minimizes (1/2) 1 2 (translateGauge ω) := by
  refine ⟨translateGauge_ti h.1,fun η hη => ?_⟩
  rw [forward_energy h.1]
  have he := h.2 _ (translateGauge_ti hη)
  rw [reverse_energy hη] at he
  linarith

theorem square_to_heis (h : Square.Minimizes (1/2) 1 2 ω) : HeisMin (translateGauge ω) := by
  refine ⟨translateGauge_ti h.1,fun η hη => ?_⟩
  rw [reverse_energy h.1]
  have he := h.2 _ (translateGauge_ti hη)
  rw [forward_energy hη] at he
  linarith

theorem heis_exists : ∃ ω, HeisMin ω := by
  obtain ⟨ω,ho,_,_⟩ := M_attained (1/2) 1 2
  exact ⟨_,square_to_heis ho.1⟩

theorem min_iff_energy : HeisMin ω ↔ TI ω ∧ heisEnergy ω = eStar := by
  constructor
  · intro h
    have he := (heis_to_square h).pressure
    rw [forward_energy h.1] at he
    exact ⟨h.1,by unfold eStar; linarith⟩
  rintro ⟨h,he⟩
  have hb : Square.Minimizes (1/2) 1 2 (translateGauge ω) := by
    apply Square.min_iff.mpr
    exact ⟨translateGauge_ti h,by rw [forward_energy h,he,eStar]; ring⟩
  refine ⟨h,fun η hη => ?_⟩
  have hm := hb.2 _ (translateGauge_ti hη)
  rwa [forward_energy h,forward_energy hη,sub_le_sub_iff_right] at hm

theorem SymMin.min (h : SymMin ω) : HeisMin ω :=
  min_iff_energy.mpr ⟨h.ti,h.energy⟩

theorem SymMin.checked (h : SymMin ω) : Square.Minimizes (1/2) 1 2 (gauge ω) := by
  rw [← even_fixed (h.iso.azimuth (-1) (by simp))]
  exact heis_to_square h.min

theorem gauge_checker (ω : State) (F : Finset Cell) :
    checkerWindow (gauge ω) F = checkerWindow ω F := by
  have he (x y) : checkerCorr (gauge ω) x y = checkerCorr ω x y :=
    congrArg (stagger x * stagger y * ·) (gauge_zz ω x y)
  simp only [checkerWindow,he]

theorem gauge_bz (ω : State) : bz (gauge ω) = bz ω := by simp only [bz,gauge_checker]

theorem window_factor (h : TI ω) (hi : Isotropic ω) (F : Finset Cell) :
    window (gauge ω) F = 2 * checkerWindow ω F := by
  have he (x y : Cell) : (corr (gauge ω) x y).re = 2 * checkerCorr ω x y := by
    rw [gauge_corr,ε,ε,← Complex.ofReal_mul,Complex.re_ofReal_mul,isotropic_pair h hi]
    change _ = 2 * (stagger x * stagger y * zz ω x y)
    ring
  rw [window,checkerWindow,← mul_div_assoc]
  simp_rw [he,← Finset.mul_sum]
  congr 2
  simp only [Finset.sum_coe_sort]
  exact (Finset.sum_coe_sort F (fun i => ∑ j ∈ F, checkerCorr ω i j)).symm

theorem condensate_factor (h : TI ω) (hi : Isotropic ω) :
    condensate (gauge ω) = 2 * bz ω := by
  have hg := condensate_limit (gauge_ti h (hi.azimuth _ (by simp)))
  simp_rw [← square_eq,window_factor h hi] at hg
  exact tendsto_nhds_unique hg ((bz_limit h).const_mul 2)

theorem radius_nonneg : 0 ≤ R := div_nonneg (M_nonneg ..) (by norm_num)

end Hubbard

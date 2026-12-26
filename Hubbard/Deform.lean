module

public import Hubbard.TicketPowers

@[expose] public section
noncomputable section
open Classical Filter Topology Complex Finset
open scoped ComplexConjugate
namespace Hubbard.Trig
variable {n N : ℕ} {k : ℤ} {x y M R : ℝ}
variable {c θ t : ℝ} {s ζ : ℂ}

/-- Complex projection on the two real axes of one chart. -/
def project2 (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*I

@[simp] theorem project2_re (x y : ℝ) : (project2 x y).re = x := by simp [project2]

@[simp] theorem project2_im (x y : ℝ) : (project2 x y).im = y := by simp [project2]

theorem project2_unique (s : ℂ) : project2 s.re s.im = s := re_add_im s

def mix (θ : ℝ) (s : ℂ) : ℝ := Real.cos θ * s.re + Real.sin θ * s.im

def ray (θ : ℝ) := wave 1 θ

@[simp] theorem norm_ray (θ : ℝ) : ‖ray θ‖ = 1 := norm_wave _ _

theorem ray_eq (θ : ℝ) : ray θ = project2 (Real.cos θ) (Real.sin θ) := by
  simp [ray,wave,project2,exp_mul_I]

theorem turn_eq (θ : ℝ) : turn θ = ray θ * ray θ := by
  rw [turn,ray,← wave_add]
  norm_num

@[simp] theorem norm_turn (θ : ℝ) : ‖turn θ‖ = 1 := by simp [turn_eq]

theorem rotate (θ : ℝ) (s : ℂ) :
    s + turn θ * conj s = 2 * ray θ * (mix θ s:ℂ) := by
  rw [turn_eq,ray_eq]
  apply Complex.ext <;> simp [mix,project2,-ofReal_cos,-ofReal_sin]
  · linear_combination -s.re * Real.cos_sq_add_sin_sq θ
  · linear_combination -s.im * Real.cos_sq_add_sin_sq θ

def raw (s : ℂ) := 1 - s/64

def move (c : ℝ) (s : ℂ) := ((c:ℂ)-conj s)/64

def offset (c θ : ℝ) := 1 + turn θ * (c:ℂ)/64

def slope (θ : ℝ) := -ray θ / 2

def realInput (θ : ℝ) (s : ℂ) := mix θ s / 16

theorem deform (c θ : ℝ) (s : ℂ) :
    raw s + turn θ * move c s = offset c θ + (realInput θ s:ℂ) * slope θ := by
  simp only [raw,move,offset,realInput,slope]
  push_cast
  linear_combination (-1/64:ℂ) * rotate θ s

def Modest (s : ℂ) : Prop := |s.re| ≤ 8 ∧ |s.im| ≤ 8

def Close (c : ℝ) (s : ℂ) : Prop := c ≤ s.re ∧ |s.im| ≤ c/8

theorem Modest.input (hs : Modest s) (θ : ℝ) : |realInput θ s| ≤ 1 := by
  rw [realInput,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  have hv := abs_add_le (Real.cos θ * s.re) (Real.sin θ * s.im)
  rw [abs_mul,abs_mul] at hv
  have hx := mul_le_of_le_one_left (abs_nonneg s.re) (Real.abs_cos_le_one θ)
  have hy := mul_le_of_le_one_left (abs_nonneg s.im) (Real.abs_sin_le_one θ)
  unfold mix
  linarith only [hv,hx,hy,hs.1,hs.2]

theorem slope_size (θ : ℝ) : ‖slope θ‖ = 1/2 := by
  rw [slope,norm_div,norm_neg,norm_ray,Complex.norm_two]

theorem free_interior (hc : 0 ≤ c) (hc' : c ≤ 1) (hs : Modest s) (θ : ℝ) :
    Interior 3 (c/128) (offset c θ) (slope θ) (realInput θ s) := by
  have hu := hs.input θ
  refine ⟨hu,fun y hy => ?_⟩
  have hh := norm_add_le (1:ℂ) (turn θ*(c:ℂ)/64)
  rw [norm_one,norm_div,norm_mul,norm_turn,norm_real,Real.norm_eq_abs,
    abs_of_nonneg hc,Complex.norm_ofNat] at hh
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs,slope_size,offset]
  linarith only [hh,hc',hu,hy,abs_add_le (realInput θ s) y]

theorem Modest.close_bound (hs : Modest s) (h : Close c s) :
    ‖raw s + turn θ * move c s‖ ≤ 1 - 3*c/256 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_turn,one_mul,move,norm_div,Complex.norm_ofNat]
  have hm := abs_le.mp hs.1
  have hx := norm_le_abs_re_add_abs_im (raw s)
  have hy := norm_le_abs_re_add_abs_im ((c:ℂ)-conj s)
  simp [raw,div_ofNat_re,div_ofNat_im] at hx
  simp at hy
  rw [abs_of_nonpos (sub_nonpos.mpr h.1)] at hy
  rw [abs_of_nonneg (show 0 ≤ 1-s.re/64 by linarith),abs_div,abs_of_pos (by norm_num : (0:ℝ) < 64)] at hx
  unfold raw
  linarith only [hx,hy,h.2]

theorem safe_interior (hs : Modest s) (h : Close c s) (θ : ℝ) :
    Interior (1-c/128) (c/128) (offset c θ) (slope θ) (realInput θ s) := by
  refine ⟨hs.input θ,fun y hy => ?_⟩
  rw [ofReal_add,add_mul,← add_assoc,← deform]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_real,Real.norm_eq_abs,slope_size]
  linarith only [hs.close_bound (θ:=θ) h,hy]

theorem Modest.raw (hs : Modest s) : ‖Trig.raw s‖ ≤ 2 := by
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_div,Complex.norm_ofNat]
  linarith only [norm_le_abs_re_add_abs_im s,hs.1,hs.2]

theorem Close.raw (h : Close c s) (hs : Modest s) :
    ‖Trig.raw s‖ ≤ 1-c/128 := by
  have hx := norm_le_abs_re_add_abs_im (Trig.raw s)
  have hm := abs_le.mp hs.1
  simp [Trig.raw,div_ofNat_re,div_ofNat_im] at hx
  rw [abs_of_nonneg (show 0 ≤ 1-s.re/64 by linarith),abs_div,abs_of_pos (by norm_num : (0:ℝ) < 64)] at hx
  unfold Trig.raw
  linarith only [hx,h.1,h.2,abs_nonneg s.im]

end Hubbard.Trig

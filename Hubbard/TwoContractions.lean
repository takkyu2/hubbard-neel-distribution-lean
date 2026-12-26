module

public import Hubbard.ChartAmplitude

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass.Scaling
open Electron Electron.Readout Rotations Record Trig Weave Flux Cascade
variable {c C x b y z m h σ δ η α β u v w d t : ℝ}
    {i j k l a r n H N L p : ℕ} {A : Stage} {B : Allowance} {P : Atlas}
    {F : Finset Plane}

theorem amplitude_floor (hm : 0 < m) (hu : m ≤ 1) (ht : 0 < t)
    (hH : Enough H) (hr : 1 ≤ r) : t ≤ (r:ℝ)*amplitude m t H r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases le_or_gt r H with h|h
    · rw [amplitude_seed h]
      exact le_mul_of_one_le_left ht.le (by exact_mod_cast hr)
    have he := hH r h
    have hf := ih _ he.lt (by unfold mainRank;omega)
    rw [amplitude_next hH h,← mul_assoc]
    apply hf.trans
    have hp := (amplitude_bounds hm hu ht H (mainRank r)).1
    apply mul_le_mul_of_nonneg_right _ hp.le
    have hh : 2*(mainRank r:ℝ) ≤ r := by exact_mod_cast he.main
    linarith only [hh,mul_le_mul_of_nonneg_left (shrink_bounds hm hu).1
      (Nat.cast_nonneg (α:=ℝ) r)]

theorem amplitude_slow (hm : 0 < m) (hu : m ≤ 1) (ht : 0 < t)
    (hH : Enough H) (hr : H < r) :
    t ≤ 392*(depth r:ℝ)*amplitude m t H r := by
  have hf := amplitude_floor hm hu ht hH (r:=mainRank r) (by unfold mainRank;omega)
  rw [amplitude_next hH hr,← mul_assoc]
  apply hf.trans
  apply mul_le_mul_of_nonneg_right _ (amplitude_bounds hm hu ht _ _).1.le
  have hd := (hH _ hr).deep
  have hh : (mainRank r:ℝ) ≤ 196*depth r := by
    exact_mod_cast (show mainRank r ≤ 196*depth r by unfold mainRank;omega)
  linarith only [hh,mul_le_mul_of_nonneg_left (shrink_bounds hm hu).1
    (Nat.cast_nonneg (α:=ℝ) (depth r))]

theorem lower_control (hm : 0 < m) (hu : m ≤ 1) (ht : 0 < t)
    (hH : Enough H) (hr : H < r) :
    shrink m * amplitude m t H (lowerRank r) ≤ amplitude m t H (mainRank r) := by
  rcases le_or_gt (mainRank r) H with h|h
  · rw [amplitude_seed h]
    have hb := amplitude_bounds hm hu ht H (lowerRank r)
    exact (mul_le_of_le_one_left hb.1.le (shrink_bounds hm hu).2.le).trans hb.2
  rw [amplitude_next hH h]
  exact mul_le_mul_of_nonneg_left (amplitude_mono hm hu ht hH
    ((hH _ hr).overlap (hH _ h)))
    ((show (0:ℝ) ≤ 1/2 by norm_num).trans (shrink_bounds hm hu).1)

theorem double_shrink (hm : 0 < m) (hu : m ≤ 1) : 1 ≤ (1+m/24)*shrink m^2 := by
  have he : 1-m/32 ≤ shrink m^2 := by
    unfold shrink
    nlinarith only [sq_nonneg m]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+m/24))
  nlinarith only [hm, mul_le_mul_of_nonneg_left hu hm.le]

theorem amplitude_loss (hm : 0 < m) (hu : m ≤ 1) (ht : 0 < t)
    (hH : Enough H) (hr : H < r) :
    amplitude m t H (lowerRank r) ≤ (1+m/24)*amplitude m t H r := by
  have hh := mul_le_mul_of_nonneg_right (double_shrink hm hu)
    (amplitude_bounds hm hu ht H (lowerRank r)).1.le
  rw [one_mul,mul_assoc,sq,mul_assoc (shrink m)] at hh
  rw [amplitude_next hH hr]
  exact hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (lower_control hm hu ht hH hr)
    ((show (0:ℝ) ≤ 1/2 by norm_num).trans (shrink_bounds hm hu).1)) (by positivity))

end Hubbard.Compass.Scaling

module

public import Hubbard.PlaneLift

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Real
namespace Hubbard.Compass
open Electron Electron.Readout Rotations Record Trig
variable {u v w a e t : Vector} {h d b m c ε σ η r δ x y z M : ℝ} {p : Plane}
variable {ι : Type} {I J : Finset ι} {f g : ι → Vector} {w₀ w₁ : ι → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]



def mean (I : Finset ι) (f : ι → E) := (I.card:ℝ)⁻¹ • ∑ i ∈ I, f i

theorem mean_congr {f g : ι → E} (h : ∀ i ∈ I, f i = g i) : mean I f = mean I g := by
  rw [mean,mean,sum_congr rfl h]

theorem mean_const (hi : I.Nonempty) (v : E) : mean I (fun _ => v) = v := by
  have hp : 0 < I.card := card_pos.mpr hi
  rw [mean,sum_const,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]

theorem mean_add (I : Finset ι) (f g : ι → E) :
    mean I (fun i => f i+g i) = mean I f+mean I g := by
  rw [mean,sum_add_distrib,smul_add];rfl

theorem mean_sub (I : Finset ι) (f g : ι → E) :
    mean I (fun i => f i-g i) = mean I f-mean I g := by
  rw [mean,sum_sub_distrib,smul_sub];rfl

theorem mean_mul (I : Finset ι) (a : ℝ) (f : ι → E) :
    mean I (fun i => a • f i) = a • mean I f := by
  rw [mean,mean,← Finset.smul_sum,smul_comm]

theorem mean_scale (I : Finset ι) (f : ι → ℝ) (a : E) :
    mean I (fun i => f i • a) = mean I f • a := by
  rw [mean,mean,← sum_smul,smul_smul,smul_eq_mul]

theorem mean_product (I : Finset ι) (f : ι → ℝ) (a : ℝ) :
    mean I (fun i => f i*a) = mean I f * a := mean_scale I f a

theorem mean_mono (h : ∀ i ∈ I, w₀ i ≤ w₁ i) : mean I w₀ ≤ mean I w₁ :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem norm_mean_le (I : Finset ι) (f : ι → E) :
    ‖mean I f‖ ≤ mean I (fun i => ‖f i‖) := by
  rw [mean,mean,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (I.card:ℝ)⁻¹),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)

theorem mean_norm {f : ι → E} (hi : I.Nonempty) (h : ∀ i ∈ I, ‖f i‖ ≤ b) : ‖mean I f‖ ≤ b :=
  (norm_mean_le I f).trans ((mean_mono (w₁:=fun _ => b) h).trans_eq (mean_const hi _))

theorem mean_center {f : ι → E} (hi : I.Nonempty) (v : E) :
    mean I (fun i => f i-v) = mean I f-v := by rw [mean_sub,mean_const hi]



theorem mean_from {f : ι → E} {v : E} (hi : I.Nonempty) (h : ∀ i ∈ I, ‖f i-v‖ ≤ b) :
    ‖mean I f-v‖ ≤ b := by
  rw [← mean_center hi]
  exact mean_norm hi h

theorem dot_sum (a : Vector) (I : Finset ι) (f : ι → Vector) :
    dot a (∑ i ∈ I, f i) = ∑ i ∈ I, dot a (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [dot]
  | @insert i I hi ih => rw [sum_insert hi,sum_insert hi,dot_add,ih]

theorem dot_mean (a : Vector) (I : Finset ι) (f : ι → Vector) :
    dot a (mean I f) = mean I (fun i => dot a (f i)) := by
  rw [mean,dot_smul,dot_sum];rfl



theorem mean_lower (hi : I.Nonempty) (h : ∀ i ∈ I, b ≤ w₀ i) : b ≤ mean I w₀ :=
  (mean_const hi b).symm.le.trans (mean_mono h)

theorem mean_upper (hi : I.Nonempty) (h : ∀ i ∈ I, w₀ i ≤ b) : mean I w₀ ≤ b :=
  (mean_mono h).trans_eq (mean_const hi b)

def blend (I : Finset ι) (w : ι → ℝ) (f : ι → E) := mean I fun i => w i • f i

theorem blend_const (I : Finset ι) (w : ι → ℝ) (v : E) :
    blend I w (fun _ => v) = mean I w • v := mean_scale ..

theorem blend_sub (I : Finset ι) (w : ι → ℝ) (f g : ι → E) :
    blend I w (fun i => f i-g i) = blend I w f - blend I w g := by
  simp only [blend,smul_sub,mean_sub]

theorem blend_repr {f : ι → E} {v : E} (I : Finset ι) (w : ι → ℝ) :
    blend I w (fun i => f i-v) = blend I w f - mean I w • v := by
  rw [blend_sub,blend_const]

theorem blend_norm {f : ι → E} (hw : ∀ i ∈ I, 0 ≤ w₀ i) (hb : ∀ i ∈ I, ‖f i‖ ≤ b) :
    ‖blend I w₀ f‖ ≤ mean I w₀ * b := by
  rw [← mean_product]
  apply (norm_mean_le ..).trans (mean_mono _)
  intro i hi
  rw [norm_smul,Real.norm_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hb i hi) (hw i hi)


end Hubbard.Compass
